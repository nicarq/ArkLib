import Mathlib

/-! Slice 22 of the abort-bound plan: the L4 attempt rows for the exact filter `outerFilter`
(accept iff the mask lies in the outer level set `O = {ρ ≤ 13}`).

Main statements, on the definitions of `Model.lean` (all in `AkitaOffset.C1`):
* `outerFacts`, `poolUpperOuter`, `encoding_charge_outer`: the encoding charge of one L4 attempt
  for the exact filter, `Pr[the pool gives eight masks and the tested value leaves
  [−2080, 2015]] ≤ Enc.eps (E4 bl s)`, with no hypothesis.
* `adm4_prob`: one L4 attempt on a legal `S_4` with `E(S_4) ≤ 49117995/2` is admitted with
  probability at least `0.018782`.
* `row4exExact`: all 4,096 attempts are rejected with probability at most `2/10^34`.
* `l4RatioExact`: `Pr_1[pool and cap] ≤ 1.0083621 · Pr_1[admitted]`.
* `fieldLaw64`, `row5inEExact`: the field digit law that `Terminal.lean` takes as a hypothesis,
  and the L5 entry energy row for the exact filter with value `0.0010581299`.

No statement of this file has an open hypothesis.

`lean-check.sh` checks single files, so these files are restated with identical text:
`offset/lean-plan/MaskLawExact.lean` (the model, `Filter.lean`, `Terminal.lean`, the pool law and
the mask law of the exact filter), and the parts of `offset/lean-plan/Encoding.lean` (the
encoding charge) and `offset/lean-plan/FieldDigits.lean` (the digit law up to `fZ_le_64`) that
`MaskLawExact.lean` does not already restate. `l4attempt/build.sh` copies them; the proofs of
this slice follow the copied blocks. -/

/-! # Restated: `Encoding.lean`, the generic part -/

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

end PackedConv

namespace TopRows

section Maclaurin

variable {ι : Type*} [DecidableEq ι]

/-- The elementary symmetric sum of degree `k` of `x` over `s`. -/
def esym (x : ι → ℝ) (s : Finset ι) (k : ℕ) : ℝ := ∑ t ∈ s.powersetCard k, ∏ i ∈ t, x i

omit [DecidableEq ι] in
theorem esym_nonneg {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) : 0 ≤ esym x s k :=
  sum_nonneg fun _ _ => prod_nonneg fun i _ => hx i

omit [DecidableEq ι] in
theorem esym_zero (x : ι → ℝ) (s : Finset ι) : esym x s 0 = 1 := by simp [esym]

omit [DecidableEq ι] in
theorem esym_one (x : ι → ℝ) (s : Finset ι) : esym x s 1 = ∑ i ∈ s, x i := by
  simp [esym, powersetCard_one, sum_map]

theorem esym_erase_succ (x : ι → ℝ) {s : Finset ι} {i : ι} (hi : i ∈ s) (k : ℕ) :
    esym x s (k + 1) = x i * esym x (s.erase i) k + esym x (s.erase i) (k + 1) := by
  have hs : s = insert i (s.erase i) := (insert_erase hi).symm
  have hni : i ∉ s.erase i := notMem_erase i s
  conv_lhs => rw [hs]
  unfold esym
  rw [powersetCard_succ_insert hni, sum_union, add_comm]
  · congr 1
    rw [sum_image, mul_sum]
    · refine sum_congr rfl fun t ht => ?_
      rw [prod_insert]
      exact fun h => hni (mem_powersetCard.mp ht |>.1 h)
    · intro t ht t' ht' h
      have h1 : i ∉ t := fun h => hni (mem_powersetCard.mp ht |>.1 h)
      have h2 : i ∉ t' := fun h => hni (mem_powersetCard.mp ht' |>.1 h)
      rw [← erase_insert h1, ← erase_insert h2, h]
  · rw [disjoint_left]
    intro t ht ht'
    obtain ⟨t', _, rfl⟩ := mem_image.mp ht'
    exact hni (mem_powersetCard.mp ht |>.1 (mem_insert_self i t'))

theorem sum_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, esym x (s.erase i) k = ((#s : ℝ) - k) * esym x s k := by
  unfold esym
  rw [sum_comm' (s' := fun t => s \ t) (t' := s.powersetCard k), mul_sum]
  · refine sum_congr rfl fun t ht => ?_
    obtain ⟨hts, hk⟩ := mem_powersetCard.mp ht
    rw [sum_const, nsmul_eq_mul, card_sdiff_of_subset hts, hk, Nat.cast_sub]
    exact hk ▸ card_le_card hts
  · intro i t
    simp only [mem_powersetCard, mem_sdiff, subset_erase]
    tauto

theorem sum_mul_esym_erase (x : ι → ℝ) (s : Finset ι) (k : ℕ) :
    ∑ i ∈ s, x i * esym x (s.erase i) k = (k + 1 : ℝ) * esym x s (k + 1) := by
  unfold esym
  have hR : (k + 1 : ℝ) * ∑ t ∈ s.powersetCard (k + 1), ∏ i ∈ t, x i =
      ∑ t ∈ s.powersetCard (k + 1), ∑ _i ∈ t, ∏ i ∈ t, x i := by
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    rw [sum_const, nsmul_eq_mul, (mem_powersetCard.mp ht).2]
    push_cast
    ring
  rw [hR]
  simp_rw [mul_sum]
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun p _ => ⟨insert p.1 p.2, p.1⟩) (fun p _ => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨hi, ⟨hts, hit⟩, hk⟩ := h
    exact ⟨⟨insert_subset hi hts, by rw [card_insert_of_notMem hit, hk]⟩, mem_insert_self _ _⟩
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h ⊢
    obtain ⟨⟨hts, hk⟩, hi⟩ := h
    exact ⟨hts hi, ⟨(erase_subset _ _).trans hts, notMem_erase _ _⟩, by
      rw [card_erase_of_mem hi, hk]; rfl⟩
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [erase_insert h.2.1.2]
  · rintro ⟨t, i⟩ h
    simp only [mem_sigma, mem_powersetCard] at h
    simp [insert_erase h.2]
  · rintro ⟨i, t⟩ h
    simp only [mem_sigma, mem_powersetCard, subset_erase] at h
    simp [prod_insert h.2.1.2]

/-- The step of Maclaurin's inequality: `n (k+2) e_{k+2} ≤ (n-k-1) e_1 e_{k+1}`. -/
theorem esym_step {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
      ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) * esym x s (k + 1) := by
  set R : ℝ := ∑ i ∈ s, x i ^ 2 * esym x (s.erase i) k with hRdef
  have h1 : (∑ i ∈ s, x i) * esym x s (k + 1) = R + (k + 2) * esym x s (k + 2) := by
    rw [sum_mul, hRdef]
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [esym_erase_succ x hi k]
    ring
  have h2 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k := by
    have h := sum_mul_esym_erase x s (k + 1)
    push_cast at h
    rw [show (k + 2 : ℝ) = k + 1 + 1 by ring, ← h, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← sum_mul_esym_erase x (s.erase i) k, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hsym : ∑ i ∈ s, ∑ j ∈ s.erase i, x j ^ 2 * esym x ((s.erase i).erase j) k =
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    rw [sum_comm' (s' := fun j => s.erase j) (t' := s)]
    · refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      rw [erase_right_comm]
    · intro i j
      simp only [mem_erase]
      tauto
  have h3 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k := by
    have hle : ∑ i ∈ s, ∑ j ∈ s.erase i, x i * x j * esym x ((s.erase i).erase j) k ≤
        ∑ i ∈ s, ∑ j ∈ s.erase i,
          (x i ^ 2 * esym x ((s.erase i).erase j) k +
            x j ^ 2 * esym x ((s.erase i).erase j) k) / 2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      have he := esym_nonneg hx ((s.erase i).erase j) k
      nlinarith [mul_nonneg (sq_nonneg (x i - x j)) he]
    refine hle.trans (le_of_eq ?_)
    simp_rw [← sum_div, sum_add_distrib]
    rw [hsym]
    ring
  have h4 : ∑ i ∈ s, ∑ j ∈ s.erase i, x i ^ 2 * esym x ((s.erase i).erase j) k =
      ((#s : ℝ) - (k + 1)) * R := by
    rw [hRdef, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sum, sum_esym_erase, card_erase_of_mem hi,
      Nat.cast_sub (card_pos.mpr ⟨i, hi⟩)]
    push_cast
    ring
  have hR : R = (∑ i ∈ s, x i) * esym x s (k + 1) - (k + 2) * esym x s (k + 2) := by linarith
  have h5 : (k + 1 : ℝ) * ((k + 2) * esym x s (k + 2)) ≤ ((#s : ℝ) - (k + 1)) * R := by
    rw [h2, ← h4]
    exact h3
  rw [hR] at h5
  nlinarith [h5]

/-- **Maclaurin's inequality** for nonnegative reals: the mean of the products over the
`k`-subsets of `s` is at most the `k`-th power of the mean. -/
theorem esym_le {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (k : ℕ) :
    esym x s k ≤ (#s).choose k * ((∑ i ∈ s, x i) / #s) ^ k := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rcases k with _ | k
    · simp [esym]
    · simp [esym, powersetCard_eq_empty.mpr (show #(∅ : Finset ι) < k + 1 by simp)]
  have hn : (0 : ℝ) < #s := by exact_mod_cast card_pos.mpr hs
  have hS : 0 ≤ ∑ i ∈ s, x i := sum_nonneg fun i _ => hx i
  induction k with
  | zero => simp [esym_zero]
  | succ k ih =>
    rcases k with _ | k
    · rw [esym_one]
      simp [mul_div_cancel₀ _ hn.ne']
    · have hstep := esym_step hx s k
      rcases le_or_gt (#s) (k + 1) with hle | hlt
      · have h0 : esym x s (k + 1 + 1) = 0 := by
          unfold esym
          rw [powersetCard_eq_empty.mpr (by omega), sum_empty]
        rw [h0]
        positivity
      · have hc : ((#s).choose (k + 2) : ℝ) * (k + 2) = (#s).choose (k + 1) * ((#s : ℝ) - (k + 1)) := by
          have h := Nat.choose_succ_right_eq (#s) (k + 1)
          have h' : (((#s).choose (k + 1 + 1) * (k + 1 + 1) : ℕ) : ℝ) =
              (((#s).choose (k + 1) * (#s - (k + 1)) : ℕ) : ℝ) := by rw [h]
          rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hlt.le] at h'
          push_cast at h'
          linarith
        have hpos : (0 : ℝ) < (#s : ℝ) - (k + 1) := by
          have : ((k + 1 : ℕ) : ℝ) < #s := by exact_mod_cast hlt
          push_cast at this
          linarith
        have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
        have e1 : (#s : ℝ) * (k + 2) * esym x s (k + 2) ≤
            ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) :=
          hstep.trans (mul_le_mul_of_nonneg_left ih (mul_nonneg hpos.le hS))
        have e2 : ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
              ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1)) =
            (#s : ℝ) * (k + 2) * ((#s).choose (k + 2) * ((∑ i ∈ s, x i) / #s) ^ (k + 2)) := by
          have hcancel : (#s : ℝ) * ((∑ i ∈ s, x i) / #s) = ∑ i ∈ s, x i :=
            mul_div_cancel₀ _ hn.ne'
          calc ((#s : ℝ) - (k + 1)) * (∑ i ∈ s, x i) *
                ((#s).choose (k + 1) * ((∑ i ∈ s, x i) / #s) ^ (k + 1))
              = ((#s).choose (k + 1) * ((#s : ℝ) - (k + 1))) * (∑ i ∈ s, x i) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by ring
            _ = ((#s).choose (k + 2) * (k + 2)) * ((#s : ℝ) * ((∑ i ∈ s, x i) / #s)) *
                  ((∑ i ∈ s, x i) / #s) ^ (k + 1) := by rw [hc, hcancel]
            _ = _ := by ring
        rw [e2] at e1
        exact le_of_mul_le_mul_left e1 (by positivity)

end Maclaurin

end TopRows

namespace AkitaOffset

namespace Enc

/-! ## Signed masks and the shell -/

variable {d : ℕ}

/-- The pairing of a mask with a coefficient vector. -/
def dot (c x : Fin d → ℤ) : ℤ := ∑ i, c i * x i

/-- A signed `w`-subset of the `d` positions. Same text as `AkitaFilter.IsShell`. -/
def IsShell (w : ℕ) (c : Fin d → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #{i | c i ≠ 0} = w

instance (w : ℕ) : DecidablePred (IsShell (d := d) w) := fun c => by
  unfold IsShell
  infer_instance

/-- The full shell of signed `w`-subsets. Same text as `AkitaFilter.shell`. -/
def shell (d w : ℕ) : Finset (Fin d → ℤ) :=
  {c ∈ Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ) | IsShell w c}

theorem mem_shell {w : ℕ} {c : Fin d → ℤ} : c ∈ shell d w ↔ IsShell w c := by
  unfold shell
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  simpa using h.1 i

theorem IsShell.signed {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) (σ : Equiv.Perm (Fin d))
    (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1) : IsShell w (fun q => s q * c (σ q)) := by
  refine ⟨fun q => ?_, ?_⟩
  · rcases hs q with h | h <;> rcases hc.1 (σ q) with h' | h' | h' <;> simp [h, h']
  · rw [← hc.2]
    refine card_equiv σ fun q => ?_
    simp only [mem_filter, mem_univ, true_and]
    rcases hs q with h | h <;> simp [h]

/-- A signed permutation of the coefficients. -/
def sperm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1) :
    (Fin d → ℤ) ≃ (Fin d → ℤ) where
  toFun c := fun q => s (π.symm q) * c (π.symm q)
  invFun c := fun p => s p * c (π p)
  left_inv c := by
    funext p
    rcases hs p with h | h <;> simp [h]
  right_inv c := by
    funext q
    rcases hs (π.symm q) with h | h <;> simp [h]

theorem dot_sperm (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ) (hs : ∀ p, s p = 1 ∨ s p = -1)
    (c x : Fin d → ℤ) : dot (sperm π s hs c) x = dot c (fun p => s p * x (π p)) := by
  unfold dot
  rw [← Equiv.sum_comp π]
  refine sum_congr rfl fun p _ => ?_
  simp only [sperm, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
  ring

theorem isShell_sperm {w : ℕ} (π : Equiv.Perm (Fin d)) (s : Fin d → ℤ)
    (hs : ∀ p, s p = 1 ∨ s p = -1) (c : Fin d → ℤ) :
    IsShell w (sperm π s hs c) ↔ IsShell w c := by
  constructor
  · intro h
    have h' := h.signed π s hs
    have e : (fun q => s q * sperm π s hs c (π q)) = c := (sperm π s hs).left_inv c
    rw [e] at h'
    exact h'
  · intro h
    exact h.signed π.symm (fun q => s (π.symm q)) fun q => hs _

/-- If `|y|` is a rearrangement of `|x|`, pairing with `y` over the shell is pairing with `x`. -/
theorem exists_sperm (w : ℕ) (x y : Fin d → ℤ) (π : Equiv.Perm (Fin d))
    (h : ∀ p, |y p| = |x (π p)|) :
    ∃ τ : (Fin d → ℤ) ≃ (Fin d → ℤ), (∀ c, τ c ∈ shell d w ↔ c ∈ shell d w) ∧
      ∀ c, dot (τ c) x = dot c y := by
  let s : Fin d → ℤ := fun p => if y p = x (π p) then 1 else -1
  have hs : ∀ p, s p = 1 ∨ s p = -1 := fun p => by
    by_cases hp : y p = x (π p) <;> simp [s, hp]
  refine ⟨sperm π s hs, fun c => by rw [mem_shell, mem_shell, isShell_sperm], fun c => ?_⟩
  rw [dot_sperm]
  unfold dot
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : y p = x (π p)
  · have hsp : s p = 1 := by simp [s, hp]
    show c p * (s p * x (π p)) = c p * y p
    rw [hsp, hp]
    ring
  · have hsp : s p = -1 := by simp [s, hp]
    show c p * (s p * x (π p)) = c p * y p
    rw [hsp, (abs_eq_abs.1 (h p)).resolve_left hp]
    ring

theorem sum_rows_congr {R : ℕ} (w : ℕ) (x y : Fin R → Fin d → ℤ)
    (π : Fin R → Equiv.Perm (Fin d)) (h : ∀ r p, |y r p| = |x r (π r p)|)
    (Φ : (Fin R → ℤ) → ℝ) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d w, Φ (fun r => dot (M r) (y r)) =
      ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell d w, Φ (fun r => dot (M r) (x r)) := by
  choose τ hτ1 hτ2 using fun r => exists_sperm w (x r) (y r) (π r) (h r)
  refine sum_equiv (Equiv.piCongrRight τ) (fun M => ?_) fun M _ => ?_
  · simp only [Fintype.mem_piFinset, Equiv.piCongrRight_apply, Pi.map_apply]
    exact forall_congr' fun r => (hτ1 r (M r)).symm
  · congr 1
    funext r
    exact (hτ2 r (M r)).symm

/-- A sum of products over the shell, split by support. -/
theorem sum_shell_prod (w : ℕ) (f : Fin d → ℤ → ℝ) :
    ∑ c ∈ shell d w, ∏ p, f p (c p) =
      ∑ S ∈ powersetCard w (univ : Finset (Fin d)),
        ∏ p, if p ∈ S then f p 1 + f p (-1) else f p 0 := by
  have hmaps : ∀ c ∈ shell d w,
      (univ.filter fun i => c i ≠ 0) ∈ powersetCard w (univ : Finset (Fin d)) := fun c hc => by
    rw [mem_powersetCard]
    exact ⟨subset_univ _, (mem_shell.1 hc).2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun S hS => ?_
  have hfib : ((shell d w).filter fun c => (univ.filter fun i => c i ≠ 0) = S) =
      Fintype.piFinset fun p => if p ∈ S then ({1, -1} : Finset ℤ) else {0} := by
    ext c
    rw [mem_filter, mem_shell, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hc, rfl⟩ p
      by_cases hp : c p = 0
      · simp [hp]
      · have h1 : p ∈ univ.filter fun i => c i ≠ 0 := by simp [hp]
        simp only [h1, ↓reduceIte, mem_insert, mem_singleton]
        exact (hc.1 p).resolve_left hp
    · intro h
      have hval : ∀ p, (p ∈ S → c p = 1 ∨ c p = -1) ∧ (p ∉ S → c p = 0) := fun p => by
        have := h p
        by_cases hp : p ∈ S
        · simp only [hp, ↓reduceIte, mem_insert, mem_singleton] at this
          exact ⟨fun _ => this, fun h' => absurd hp h'⟩
        · simp only [hp, ↓reduceIte, mem_singleton] at this
          exact ⟨fun h' => absurd h' hp, fun _ => this⟩
      have hS' : (univ.filter fun i => c i ≠ 0) = S := by
        ext p
        rw [mem_filter]
        by_cases hp : p ∈ S
        · rcases (hval p).1 hp with h1 | h1 <;> simp [hp, h1]
        · simp [hp, (hval p).2 hp]
      refine ⟨⟨fun p => ?_, by rw [hS']; exact (mem_powersetCard.1 hS).2⟩, hS'⟩
      by_cases hp : p ∈ S
      · exact Or.inr ((hval p).1 hp)
      · exact Or.inl ((hval p).2 hp)
  rw [hfib, ← prod_univ_sum]
  refine prod_congr rfl fun p _ => ?_
  by_cases hp : p ∈ S <;> simp [hp]

/-! ## The hinge of the last row -/

/-- The majorant of `E (d + X)_+` for a symmetric `X` with `|X| ≤ 62` and `E X² ≤ 217/4`
(`orbit.md`: `d_+ + 4` at zero, `d_+ + 224λ/(8|d|)` for `0 < |d| < 62`, `d_+` beyond). -/
noncomputable def hinge (d : ℤ) : ℝ :=
  max (d : ℝ) 0 + (if d = 0 then 4 else if |d| < 62 then 217 / (32 * |(d : ℝ)|) else 0)

theorem max_add_max (d x : ℝ) :
    max (d + x) 0 + max (d - x) 0 = 2 * max d 0 + max (|x| - |d|) 0 := by
  rcases abs_cases x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases abs_cases d with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases max_cases (d + x) 0 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;>
    rcases max_cases (d - x) 0 with ⟨h7, h8⟩ | ⟨h7, h8⟩ <;>
    rcases max_cases d 0 with ⟨h9, h10⟩ | ⟨h9, h10⟩ <;>
    rcases max_cases (|x| - |d|) 0 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> linarith

theorem hinge_majorant (d : ℤ) : ∃ a b : ℝ, 0 ≤ a ∧
    (∀ X : ℝ, |X| ≤ 62 → max (|X| - |(d : ℝ)|) 0 ≤ a * X ^ 2 + b) ∧
    a * (217 / 4) + b ≤ 2 * (hinge d - max (d : ℝ) 0) := by
  unfold hinge
  by_cases h0 : d = 0
  · refine ⟨1 / 16, 4, by norm_num, fun X _ => ?_, by simp [h0]; norm_num⟩
    subst h0
    have := sq_abs X
    have := abs_nonneg X
    refine max_le ?_ (by positivity)
    simp only [Int.cast_zero, abs_zero, sub_zero]
    nlinarith [sq_nonneg (|X| - 8)]
  · by_cases h1 : |d| < 62
    · have hD : (0 : ℝ) < |(d : ℝ)| := abs_pos.2 (by exact_mod_cast h0)
      refine ⟨1 / (4 * |(d : ℝ)|), 0, by positivity, fun X _ => ?_, ?_⟩
      · have := sq_abs X
        refine max_le ?_ (by positivity)
        rw [add_zero, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (|X| - 2 * |(d : ℝ)|)]
      · simp only [h0, h1, ↓reduceIte, add_sub_cancel_left, add_zero]
        rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]
        field_simp
        norm_num
    · refine ⟨0, 0, le_rfl, fun X hX => ?_, by simp [h0, h1]⟩
      have hd : (62 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast not_lt.1 h1
      simp only [zero_mul, add_zero]
      exact max_le (by linarith) le_rfl

/-- The last row, averaged over a symmetric family with the second moment of `I`. -/
theorem hinge_sum {n : ℕ} (I : Finset (Fin n → ℤ)) (hneg : ∀ c ∈ I, -c ∈ I) (x : Fin n → ℤ)
    (hX : ∀ c ∈ I, |dot c x| ≤ 62)
    (h2 : ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 ≤ #I * (217 / 4)) (d : ℤ) :
    ∑ c ∈ I, max (((d + dot c x : ℤ) : ℤ) : ℝ) 0 ≤ #I * hinge d := by
  have hdn : ∀ c : Fin n → ℤ, dot (-c) x = -dot c x := fun c => by simp [dot]
  have hsym : ∑ c ∈ I, max ((d : ℝ) - (dot c x : ℤ)) 0 = ∑ c ∈ I, max ((d : ℝ) + (dot c x : ℤ)) 0 := by
    refine sum_nbij' (fun c => -c) (fun c => -c) hneg hneg (by simp) (by simp) fun c _ => ?_
    rw [hdn]
    push_cast
    ring_nf
  obtain ⟨a, b, ha, hpt, hab⟩ := hinge_majorant d
  have h3 : ∑ c ∈ I, (max ((d : ℝ) + (dot c x : ℤ)) 0 + max ((d : ℝ) - (dot c x : ℤ)) 0) ≤
      ∑ c ∈ I, (2 * max (d : ℝ) 0 + (a * ((dot c x : ℤ) : ℝ) ^ 2 + b)) := by
    refine sum_le_sum fun c hc => ?_
    rw [max_add_max]
    have : |((dot c x : ℤ) : ℝ)| ≤ 62 := by exact_mod_cast hX c hc
    linarith [hpt _ this]
  have h7 : ∑ c ∈ I, (2 * max (d : ℝ) 0 + (a * ((dot c x : ℤ) : ℝ) ^ 2 + b)) =
      #I * (2 * max (d : ℝ) 0) + a * ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 + #I * b := by
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_sum]
    ring
  rw [sum_add_distrib, hsym, h7] at h3
  have h4 : a * ∑ c ∈ I, ((dot c x : ℤ) : ℝ) ^ 2 ≤ a * (#I * (217 / 4)) :=
    mul_le_mul_of_nonneg_left h2 ha
  have h5 : (#I : ℝ) * (a * (217 / 4) + b) ≤ #I * (2 * (hinge d - max (d : ℝ) 0)) :=
    mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg _)
  have h6 : ∑ c ∈ I, max (((d + dot c x : ℤ) : ℤ) : ℝ) 0 =
      ∑ c ∈ I, max ((d : ℝ) + (dot c x : ℤ)) 0 :=
    sum_congr rfl fun c _ => by push_cast; rfl
  rw [h6]
  linarith

/-! ## A convex function on a box is at most its largest vertex value -/

theorem box_le_of_vertices {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ}
    (hg : ConvexOn ℝ Set.univ g) {a V : ℝ} (ha : 0 < a)
    (hV : ∀ v : ι → ℝ, (∀ i, v i = a ∨ v i = -a) → g v ≤ V) (x : ι → ℝ) (hx : ∀ i, |x i| ≤ a) :
    g x ≤ V := by
  have key : ∀ S : Finset ι, ∀ x : ι → ℝ, (∀ i, |x i| ≤ a) →
      (∀ i, i ∉ S → x i = a ∨ x i = -a) → g x ≤ V := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun x _ h => hV x fun i => h i (notMem_empty i)
    | insert j S hj ih =>
      intro x hx h
      have hxj := abs_le.1 (hx j)
      have ht0 : 0 ≤ (x j + a) / (2 * a) := div_nonneg (by linarith) (by linarith)
      have ht1 : (x j + a) / (2 * a) ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
      have hsplit : ((x j + a) / (2 * a)) • Function.update x j a +
          (1 - (x j + a) / (2 * a)) • Function.update x j (-a) = x := by
        funext i
        by_cases hi : i = j
        · subst hi
          simp only [Pi.add_apply, Pi.smul_apply, Function.update_self, smul_eq_mul]
          field_simp
          ring
        · simp only [Pi.add_apply, Pi.smul_apply, Function.update_of_ne hi, smul_eq_mul]
          ring
      have hup : ∀ b : ℝ, (b = a ∨ b = -a) → g (Function.update x j b) ≤ V := by
        intro b hb
        refine ih _ (fun i => ?_) fun i hi => ?_
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            rcases hb with rfl | rfl
            · rw [abs_of_pos ha]
            · rw [abs_neg, abs_of_pos ha]
          · rw [Function.update_of_ne hij]
            exact hx i
        · by_cases hij : i = j
          · subst hij
            rw [Function.update_self]
            exact hb
          · rw [Function.update_of_ne hij]
            exact h i fun hmem => (mem_insert.1 hmem).elim hij hi
      have hc := hg.2 (Set.mem_univ (Function.update x j a))
        (Set.mem_univ (Function.update x j (-a))) ht0 (sub_nonneg.2 ht1) (by ring)
      rw [hsplit] at hc
      have h1 := hup a (Or.inl rfl)
      have h2 := hup (-a) (Or.inr rfl)
      simp only [smul_eq_mul] at hc
      nlinarith
  exact key univ x hx fun i hi => absurd (mem_univ i) hi

end Enc

end AkitaOffset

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

namespace AkitaOffset

namespace Enc

open PackedConv

/-! ## The numbers, evaluated by the kernel

`encoding/charge.py` recomputes each literal below from `budget.encoding_bound(True)`. -/

section Numbers

/-- `∑ l < n, f l` as a recursion that the kernel evaluates. -/
def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ l ∈ range n, f l := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => rw [sumTo, ih, sum_range_succ]

/-- `lcm (1, …, 61)`, the common denominator of the hinge. -/
def lcm61 : ℕ := 591133442051411133755680800

theorem lcm61_dvd : ∀ a, a < 62 → a ≠ 0 → lcm61 % a = 0 := by decide +kernel

/-- `32 · lcm61` times the part of the hinge beyond `d_+`, at distance `a` from the pivot. -/
def extraN (a : ℕ) : ℕ := if a = 0 then 128 * lcm61 else if a < 62 then 217 * lcm61 / a else 0

/-- `32 · lcm61 · hinge (v − H)`. -/
def hingeN (v H : ℕ) : ℕ :=
  if H ≤ v then (v - H) * (32 * lcm61) + extraN (v - H) else extraN (H - v)

/-- The weight of the value `16 · (g − 1792)` of seven rows: the hinges of the 64 upper tails
(pivot `2000 − v`, slope `1/48`) and of the 64 lower tails (pivot `2000 + v`, slope `1/49`),
times `48 · 49 · 32 · lcm61`. -/
def Ftot (g : ℕ) : ℕ :=
  49 * sumTo 64 (fun v => hingeN (16 * g) (30672 - v)) +
    48 * sumTo 64 (fun v => hingeN (16 * g) (30672 + v))

/-- The magnitudes of `pack (16, …, 16)` in units of 16: 32 singles, 48 pair sums, 48 pair
differences. -/
def uvec (p : Fin 128) : ℕ :=
  if p.val < 16 then 1 else if p.val < 64 then 2 else if p.val < 80 then 1 else 0

/-- `48 · 49 · 32 · lcm61` times the sum over `R` shell rows of weight `W` at a vertex of the 128
hinges. The packed law of one row is a product of 128 cell laws in base `β₁`; its slice at `W`
hits is rewritten in base `β` and raised to the power `R`. -/
def Fsum (β₁ β L W R : ℕ) : ℕ :=
  wsum β Ftot (R * L + 1) 0
    (repack β₁ β L
      ((cellNum β₁ L 1 ^ 32 * cellNum β₁ L 2 ^ 48 * cellNum β₁ L 0 ^ 48) / β₁ ^ (W * L) % β₁ ^ L) ^ R)

def FsumVal : ℕ := 415990284164894152238642509520398366683613386228434495808004687820107776078599910692141968800682479268449552830320648801486485706557142914634464612666701433254479838888570521886949349022145574513111369195686944494420794346132928877358890072710882970778469740734084235504601613050348953185355300864

theorem Fsum_eq : Fsum (2 ^ 203) (2 ^ 1421) 513 31 7 = FsumVal := by decide +kernel

theorem three_pow_lt : 3 ^ 128 < 2 ^ 203 := by decide +kernel

theorem three_pow_seven_lt : (3 ^ 128) ^ 7 < 2 ^ 1421 := by decide +kernel

theorem uvec_le (p : Fin 128) : uvec p ≤ 2 := by
  unfold uvec
  split_ifs <;> omega

theorem uvec_image : (univ : Finset (Fin 128)).image uvec = {1, 2, 0} := by decide +kernel

theorem uvec_count :
    #{p : Fin 128 | uvec p = 1} = 32 ∧ #{p : Fin 128 | uvec p = 2} = 48 ∧
      #{p : Fin 128 | uvec p = 0} = 48 := by decide +kernel

theorem prod_uvec (F : ℕ → ℕ) : ∏ p : Fin 128, F (uvec p) = F 1 ^ 32 * F 2 ^ 48 * F 0 ^ 48 := by
  rw [prod_comp F uvec, uvec_image, prod_insert (by decide), prod_insert (by decide),
    prod_singleton, uvec_count.1, uvec_count.2.1, uvec_count.2.2]
  ring

theorem sum_vertex_of {β₁ β L : ℕ} (W R : ℕ) (hL : 4 * 128 < L) (hβ1 : 3 ^ 128 < β₁)
    (hβ : (3 ^ 128) ^ R < β) :
    ∑ M ∈ Fintype.piFinset fun _ : Fin R => shell 128 W, Ftot (∑ r, Vn uvec (M r)) =
      Fsum β₁ β L W R := by
  rw [sum_rows_eq uvec uvec_le W R hL hβ1 hβ Ftot, prod_uvec]
  rfl

/-- **The seven-row hinge sum at a vertex**, exactly. -/
theorem sum_vertex :
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Ftot (∑ r, Vn uvec (M r)) = FsumVal :=
  (sum_vertex_of 31 7 (by norm_num) three_pow_lt three_pow_seven_lt).trans Fsum_eq

/-- The number of signed 31-subsets of 128 positions. -/
def cardShell : ℕ := 1046949673839956231392050469602223718400

theorem choose_eq : Nat.choose 128 31 * 2 ^ 31 = cardShell := by decide +kernel

/-- The first ceiling `Hc` against the exact hinge sum. -/
theorem H_nat : 128 * 25 ^ 7 * FsumVal * 10 ^ 30 ≤
    2310314239391115540403908 * (12 ^ 7 * 64 * 48 * 49 * (32 * lcm61) * cardShell ^ 7) := by
  decide +kernel

/-- The chord of `cosh` through `32`, for `r = 5119/5000`, cleared of denominators. -/
theorem chord32 : ∀ v, v < 33 →
    32 ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ 32 * 5000 ^ 32) ≤
      v ^ 2 * (5119 ^ 32 - 5000 ^ 32) ^ 2 * (5119 ^ v * 5000 ^ v) := by decide +kernel

/-- The chord of `cosh` through `62`. -/
theorem chord62 : ∀ v, v < 63 →
    62 ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ 62 * 5000 ^ 62) ≤
      v ^ 2 * (5119 ^ 62 - 5000 ^ 62) ^ 2 * (5119 ^ v * 5000 ^ v) := by decide +kernel

/-- `5119^2112` times the sum of `r^(-n)` over the 128 thresholds `n = 1985, …, 2112`. -/
def Rn : ℕ :=
  sumTo 64 fun v => 5000 ^ (2048 - v) * 5119 ^ (64 + v) + 5000 ^ (2049 + v) * 5119 ^ (63 - v)

/-- The intercept `Cc` against its exact value. -/
theorem C_nat :
    128 * 25 ^ 7 * Rn * (8 * 3844 * (5119 ^ 62 * 5000 ^ 62) + 217 * (5119 ^ 62 - 5000 ^ 62) ^ 2) *
        10 ^ 30 ≤
      74939069741553 * (12 ^ 7 * 64 * 5119 ^ 2112 * (8 * 3844 * (5119 ^ 62 * 5000 ^ 62))) := by
  decide +kernel

/-- The slope `Mc` against its exact value. -/
theorem M_nat : (5119 ^ 32 - 5000 ^ 32) ^ 2 * 10 ^ 30 ≤
    323584740045928169205139 * (2 * (5119 ^ 32 * 5000 ^ 32) * (1024 * 7 * 128)) := by decide +kernel

/-- The second ceiling at the cut `361267` is below the first. -/
theorem cut_nat : 74939069741553 * (10 ^ 30 + 323584740045928169205139 * 361267) ^ 217 ≤
    2310314239391115540403908 * (10 ^ 30) ^ 217 := by decide +kernel

end Numbers

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

open TopRows

/-! ## The hinge and the chord of `cosh` as real numbers -/

theorem hinge_natCast (n : ℕ) :
    hinge (n : ℤ) = n + (if n = 0 then 4 else if n < 62 then 217 / (32 * (n : ℝ)) else 0) := by
  by_cases h0 : n = 0
  · subst h0
    simp [hinge]
  · have e1 : (n : ℤ) ≠ 0 := by exact_mod_cast h0
    have e3 : |((n : ℤ) : ℝ)| = n := by
      rw [Int.cast_natCast]
      exact abs_of_nonneg (Nat.cast_nonneg n)
    have e4 : max (((n : ℤ) : ℝ)) 0 = n := by
      rw [Int.cast_natCast]
      exact max_eq_left (Nat.cast_nonneg n)
    by_cases h1 : n < 62
    · have e2 : |(n : ℤ)| < 62 := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast h1
      simp only [hinge, e1, e2, h0, h1, ↓reduceIte, e3, e4]
    · have e2 : ¬ |(n : ℤ)| < 62 := by
        rw [abs_of_nonneg (Int.natCast_nonneg n)]
        exact_mod_cast h1
      simp only [hinge, e1, e2, h0, h1, ↓reduceIte, e4]

theorem hinge_neg_natCast (n : ℕ) (h0 : n ≠ 0) :
    hinge (-(n : ℤ)) = if n < 62 then 217 / (32 * (n : ℝ)) else 0 := by
  have e1 : -(n : ℤ) ≠ 0 := by
    rw [neg_ne_zero]
    exact_mod_cast h0
  have e3 : |((-(n : ℤ) : ℤ) : ℝ)| = n := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg]
    exact abs_of_nonneg (Nat.cast_nonneg n)
  have e4 : max (((-(n : ℤ) : ℤ) : ℝ)) 0 = 0 := by
    rw [Int.cast_neg, Int.cast_natCast]
    exact max_eq_right (neg_nonpos.2 (Nat.cast_nonneg n))
  by_cases h1 : n < 62
  · have e2 : |(-(n : ℤ))| < 62 := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast h1
    simp only [hinge, e1, e2, h1, ↓reduceIte, e3, e4, zero_add]
  · have e2 : ¬ |(-(n : ℤ))| < 62 := by
      rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]
      exact_mod_cast h1
    simp only [hinge, e1, e2, h1, ↓reduceIte, e4, zero_add]

theorem extraN_cast (a : ℕ) : (extraN a : ℝ) =
    32 * lcm61 * (if a = 0 then 4 else if a < 62 then 217 / (32 * (a : ℝ)) else 0) := by
  unfold extraN
  by_cases h0 : a = 0
  · subst h0
    simp only [↓reduceIte]
    push_cast
    ring
  · by_cases h1 : a < 62
    · simp only [h0, h1, ↓reduceIte]
      have hd : a ∣ 217 * lcm61 :=
        Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero (lcm61_dvd a h1 h0)) _
      have ha : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 h0
      rw [Nat.cast_div hd ha]
      push_cast
      field_simp
    · simp [h0, h1]

theorem hingeN_cast (v H : ℕ) : (hingeN v H : ℝ) = 32 * lcm61 * hinge ((v : ℤ) - H) := by
  unfold hingeN
  by_cases h : H ≤ v
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : ((H + n : ℕ) : ℤ) - H = (n : ℤ) := by push_cast; ring
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), e, hinge_natCast, Nat.add_sub_cancel_left]
    push_cast
    rw [extraN_cast]
    ring
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt (not_le.1 h)
    have e : (v : ℤ) - ((v + n + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
    have e' : v + n + 1 - v = n + 1 := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), e, hinge_neg_natCast _ (Nat.succ_ne_zero n), e', extraN_cast]
    simp

/-- `Ftot` at the shifted value of seven rows is the scaled sum of the 128 hinges. -/
theorem Ftot_cast (g : ℕ) (D : ℤ) (hg : (g : ℤ) = D + 1792) :
    (Ftot g : ℝ) = 32 * lcm61 *
      (49 * ∑ v ∈ range 64, hinge (16 * D - (2000 - (v : ℤ))) +
        48 * ∑ v ∈ range 64, hinge (16 * D - (2000 + (v : ℤ)))) := by
  unfold Ftot
  rw [sumTo_eq, sumTo_eq]
  push_cast
  have h1 : ∀ v ∈ range 64, (hingeN (16 * g) (30672 - v) : ℝ) =
      32 * lcm61 * hinge (16 * D - (2000 - (v : ℤ))) := fun v hv => by
    have hv' := mem_range.1 hv
    rw [hingeN_cast]
    congr 2
    omega
  have h2 : ∀ v ∈ range 64, (hingeN (16 * g) (30672 + v) : ℝ) =
      32 * lcm61 * hinge (16 * D - (2000 + (v : ℤ))) := fun v _ => by
    rw [hingeN_cast]
    congr 2
    omega
  rw [sum_congr rfl h1, sum_congr rfl h2, ← mul_sum, ← mul_sum]
  ring

/-- The Chernoff base `r = 1.0238` of `orbit.md`. -/
noncomputable def rr : ℝ := 5119 / 5000

/-- `(cosh (L log r) − 1) / L²`. -/
noncomputable def kap (L : ℕ) : ℝ := ((rr ^ L + (rr ^ L)⁻¹) / 2 - 1) / (L : ℝ) ^ 2

theorem rr_pos : 0 < rr := by unfold rr; norm_num

theorem one_le_rr : 1 ≤ rr := by unfold rr; norm_num

theorem cosh_sub_one (v : ℕ) : (rr ^ v + (rr ^ v)⁻¹) / 2 - 1 =
    ((5119 : ℝ) ^ v - 5000 ^ v) ^ 2 / (2 * (5119 ^ v * 5000 ^ v)) := by
  unfold rr
  rw [div_pow]
  field_simp
  ring

theorem kap_nonneg (L : ℕ) : 0 ≤ kap L := by
  unfold kap
  rw [cosh_sub_one]
  positivity

theorem chord_real (L : ℕ) (hL : 0 < L)
    (hnat : ∀ v, v < L + 1 →
      L ^ 2 * (5119 ^ v - 5000 ^ v) ^ 2 * (5119 ^ L * 5000 ^ L) ≤
        v ^ 2 * (5119 ^ L - 5000 ^ L) ^ 2 * (5119 ^ v * 5000 ^ v))
    (z : ℤ) (hz : |z| ≤ L) : rr ^ z + rr ^ (-z) ≤ 2 * (1 + kap L * (z : ℝ) ^ 2) := by
  obtain ⟨v, hv⟩ := Int.eq_nat_or_neg z
  have hvL : v < L + 1 := by
    rcases hv with rfl | rfl
    · rw [abs_of_nonneg (Int.natCast_nonneg v)] at hz
      omega
    · rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg v)] at hz
      omega
  have e1 : rr ^ z + rr ^ (-z) = rr ^ v + (rr ^ v)⁻¹ := by
    rcases hv with rfl | rfl
    · rw [zpow_neg, zpow_natCast]
    · rw [neg_neg, zpow_neg, zpow_natCast, add_comm]
  have e2 : (z : ℝ) ^ 2 = (v : ℝ) ^ 2 := by
    rcases hv with rfl | rfl <;> simp
  rw [e1, e2]
  have h5 : ∀ n : ℕ, (5000 : ℕ) ^ n ≤ 5119 ^ n := fun n => Nat.pow_le_pow_left (by norm_num) n
  have hc : (L : ℝ) ^ 2 * ((5119 : ℝ) ^ v - 5000 ^ v) ^ 2 * (5119 ^ L * 5000 ^ L) ≤
      (v : ℝ) ^ 2 * ((5119 : ℝ) ^ L - 5000 ^ L) ^ 2 * (5119 ^ v * 5000 ^ v) := by
    have := (Nat.cast_le (α := ℝ)).2 (hnat v hvL)
    push_cast [Nat.cast_sub (h5 v), Nat.cast_sub (h5 L)] at this
    exact this
  have hLr : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have key : (rr ^ v + (rr ^ v)⁻¹) / 2 - 1 ≤ kap L * (v : ℝ) ^ 2 := by
    unfold kap
    rw [cosh_sub_one, cosh_sub_one, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
      (by positivity)]
    linarith
  linarith

theorem zpow_sum' {ι : Type*} (s : Finset ι) {a : ℝ} (ha : a ≠ 0) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, zpow_add₀ ha, ih]

theorem card_shell (d w : ℕ) : (#(shell d w) : ℝ) = d.choose w * 2 ^ w := by
  have h := sum_shell_prod w (fun (_ : Fin d) (_ : ℤ) => (1 : ℝ))
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at h
  rw [h]
  have h2 : ∀ S ∈ powersetCard w (univ : Finset (Fin d)),
      (∏ p : Fin d, if p ∈ S then (1 + 1 : ℝ) else 1) = 2 ^ w := fun S hS => by
    rw [prod_ite_mem, univ_inter, prod_const, (mem_powersetCard.1 hS).2]
    norm_num
  rw [sum_congr rfl h2, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem card_shell_128 : (#(shell 128 31) : ℝ) = cardShell := by
  rw [card_shell, ← choose_eq]
  push_cast
  ring

/-- The arithmetic-geometric mean inequality for seven nonnegative reals, from Maclaurin. -/
theorem prod_seven_le (a : Fin 7 → ℝ) (ha : ∀ r, 0 ≤ a r) : ∏ r, a r ≤ ((∑ r, a r) / 7) ^ 7 := by
  have h := esym_le ha (univ : Finset (Fin 7)) 7
  have hp : powersetCard 7 (univ : Finset (Fin 7)) = {univ} := by
    have := powersetCard_self (univ : Finset (Fin 7))
    simpa using this
  simpa [esym, hp] using h

/-- The moment generating function of one shell row (`fullrank/retries.md`: Maclaurin and the
chord of `cosh` through 32). -/
theorem shell_mgf (y : Fin 128 → ℤ) (hy : ∀ i, |y i| ≤ 32) :
    ∑ c ∈ shell 128 31, rr ^ dot c y ≤
      #(shell 128 31) * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128) ^ 31 := by
  have h1 : ∀ c ∈ shell 128 31, rr ^ dot c y = ∏ p, rr ^ (c p * y p) := fun c _ => by
    unfold dot
    exact zpow_sum' _ rr_pos.ne' _
  rw [sum_congr rfl h1, sum_shell_prod 31 (fun p e => rr ^ (e * y p))]
  have h2 : ∀ S ∈ powersetCard 31 (univ : Finset (Fin 128)),
      (∏ p, if p ∈ S then rr ^ (1 * y p) + rr ^ (-1 * y p) else rr ^ (0 * y p)) =
        ∏ p ∈ S, (rr ^ y p + rr ^ (-y p)) := fun S _ => by
    rw [← univ_inter S, ← prod_ite_mem]
    refine prod_congr rfl fun p _ => ?_
    simp
  rw [sum_congr rfl h2]
  have hx : ∀ p, 0 ≤ rr ^ y p + rr ^ (-y p) := fun p =>
    add_nonneg (zpow_nonneg rr_pos.le _) (zpow_nonneg rr_pos.le _)
  have h3 := esym_le hx (univ : Finset (Fin 128)) 31
  unfold esym at h3
  refine h3.trans ?_
  rw [card_univ, Fintype.card_fin, card_shell]
  have h4 : ∑ p, (rr ^ y p + rr ^ (-y p)) ≤
      2 * (128 + kap 32 * ∑ i, ((y i : ℤ) : ℝ) ^ 2) := by
    have h5 : ∀ p ∈ (univ : Finset (Fin 128)),
        rr ^ y p + rr ^ (-y p) ≤ 2 * (1 + kap 32 * ((y p : ℤ) : ℝ) ^ 2) := fun p _ =>
      chord_real 32 (by norm_num) chord32 (y p) (by exact_mod_cast hy p)
    refine (sum_le_sum h5).trans_eq ?_
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
    simp
  have h6 : (∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ) ≤
      2 * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128) := by
    rw [div_le_iff₀ (by norm_num)]
    push_cast
    linarith
  have h7 : 0 ≤ (∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ) :=
    div_nonneg (sum_nonneg fun p _ => hx p) (by positivity)
  calc ((128 : ℕ).choose 31 : ℝ) * ((∑ p, (rr ^ y p + rr ^ (-y p))) / ((128 : ℕ) : ℝ)) ^ 31
      ≤ ((128 : ℕ).choose 31 : ℝ) *
          (2 * (1 + kap 32 * (∑ i, ((y i : ℤ) : ℝ) ^ 2) / 128)) ^ 31 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h7 h6 31) (Nat.cast_nonneg _)
    _ = _ := by ring

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

open TopRows

/-! ## One coordinate of the response: the two ceilings -/

/-- `pack (16, …, 16)` in units of 16. -/
def uZ (p : Fin 128) : ℤ := (uvec p : ℤ)

/-- Seven rows of committed cells are dominated by the vertex: for every convex `φ`, the sum of
`φ` over seven shell masks is at most its value at the cells `pack (±16, …, ±16)`. -/
def Dominated (y : Fin 7 → Fin 128 → ℤ) : Prop :=
  ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ ((∑ r, dot (M r) (y r) : ℤ)) ≤
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ ((16 * ∑ r, dot (M r) uZ : ℤ))

/-- What the proof reads of the inner set `I` (`orbit.md`, "Sampling law"): it lies in the
shell, it is symmetric, it has at least `12/25` of the shell, and its second-moment matrix is at
most `(31/128)·Id`. -/
structure Facts (I : Finset (Fin 128 → ℤ)) : Prop where
  sub : I ⊆ shell 128 31
  neg : ∀ c ∈ I, -c ∈ I
  mass : 12 * #(shell 128 31) ≤ 25 * #I
  second : ∀ x : Fin 128 → ℝ,
    ∑ c ∈ I, (∑ i, x i * (c i : ℝ)) ^ 2 ≤ #I * (31 / 128) * ∑ i, x i ^ 2

/-- The response coordinate: seven rows against `y` and the last row against `x7`. -/
def Zrow (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ)
    (a : (Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) : ℤ :=
  ∑ r, dot (a.1 r) (y r) + dot a.2 x7

/-- The mask tuples in `I^7 × I` whose coordinate is at least `U`. -/
def upSet (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) (U : ℤ) :
    Finset ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) :=
  {a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I | U ≤ Zrow y x7 a}

theorem dot_neg_right {d : ℕ} (c x : Fin d → ℤ) : dot c (fun i => -x i) = -dot c x := by
  simp [dot]

theorem Zrow_neg (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ)
    (a : (Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) :
    Zrow (fun r i => -y r i) (fun i => -x7 i) a = -Zrow y x7 a := by
  simp [Zrow, dot_neg_right, add_comm]

theorem abs_dot_le (c x : Fin 128 → ℤ) (hc : c ∈ shell 128 31) (hx : ∀ i, |x i| ≤ 2) :
    |dot c x| ≤ 62 := by
  have hs := mem_shell.1 hc
  have e : ∑ i, |c i| = ((hits c : ℕ) : ℤ) := by
    unfold hits
    push_cast
    rfl
  have hh := hits_eq c hs.1
  rw [hs.2] at hh
  unfold dot
  calc |∑ i, c i * x i| ≤ ∑ i, |c i * x i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |c i| * 2 := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _)
    _ = 62 := by
        rw [← sum_mul, e, hh]
        norm_num

section Tails

variable {I : Finset (Fin 128 → ℤ)} (hI : Facts I)

include hI

theorem last_sq (x7 : Fin 128 → ℤ) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    ∑ c ∈ I, ((dot c x7 : ℤ) : ℝ) ^ 2 ≤ #I * (217 / 4) := by
  have h := hI.second (fun i => (x7 i : ℝ))
  have e : ∀ c : Fin 128 → ℤ, (∑ i, (x7 i : ℝ) * (c i : ℝ)) = ((dot c x7 : ℤ) : ℝ) := fun c => by
    unfold dot
    push_cast
    exact sum_congr rfl fun i _ => mul_comm _ _
  simp only [e] at h
  have hx : (∑ i, ((x7 i : ℤ) : ℝ) ^ 2) ≤ 224 := by exact_mod_cast hxs
  have h2 : (#I : ℝ) * (31 / 128) * ∑ i, ((x7 i : ℤ) : ℝ) ^ 2 ≤ #I * (31 / 128) * 224 :=
    mul_le_mul_of_nonneg_left hx (by positivity)
  linarith

/-- **The hinge ceiling for one tail** (`orbit.md`, "The encoding charge"). -/
theorem first_tail (y : Fin 7 → Fin 128 → ℤ) (hy : Dominated y) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) (U h : ℤ) :
    ((U - h : ℤ) : ℝ) * #(upSet I y x7 U) ≤
      #I * ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        hinge (16 * ∑ r, dot (M r) uZ - h) := by
  set Φ : ℝ → ℝ := fun t => ∑ c ∈ I, max (t + ((dot c x7 - h : ℤ) : ℝ)) 0 with hΦ
  have hΦ0 : ∀ t, 0 ≤ Φ t := fun t => sum_nonneg fun c _ => le_max_right _ _
  have hΦc : ConvexOn ℝ Set.univ Φ := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab => ?_⟩
    simp only [hΦ, smul_eq_mul, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    have e : a * s + b * t + ((dot c x7 - h : ℤ) : ℝ) =
        a * (s + ((dot c x7 - h : ℤ) : ℝ)) + b * (t + ((dot c x7 - h : ℤ) : ℝ)) := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    rw [e]
    exact max_le
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have s1 : ((U - h : ℤ) : ℝ) * #(upSet I y x7 U) ≤
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, max (((Zrow y x7 a - h : ℤ)) : ℝ) 0 := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun a ha => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => le_max_right _ _)
    have := (mem_filter.1 ha).2
    refine le_trans ?_ (le_max_left _ _)
    exact_mod_cast sub_le_sub_right this h
  have s2 : ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I,
      max (((Zrow y x7 a - h : ℤ)) : ℝ) 0 =
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => I, Φ ((∑ r, dot (M r) (y r) : ℤ)) := by
    rw [sum_product]
    refine sum_congr rfl fun M _ => sum_congr rfl fun c _ => ?_
    congr 1
    unfold Zrow
    push_cast
    ring
  have s3 : ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => I, Φ ((∑ r, dot (M r) (y r) : ℤ)) ≤
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Φ ((∑ r, dot (M r) (y r) : ℤ)) :=
    sum_le_sum_of_subset_of_nonneg (Fintype.piFinset_subset _ _ fun _ => hI.sub)
      fun M _ _ => hΦ0 _
  have s4 := hy Φ hΦc
  have s5 : ∀ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      Φ ((16 * ∑ r, dot (M r) uZ : ℤ)) ≤ #I * hinge (16 * ∑ r, dot (M r) uZ - h) := fun M _ => by
    have := hinge_sum I hI.neg x7 (fun c hc => abs_dot_le c x7 (hI.sub hc) hx2) (last_sq hI x7 hxs)
      (16 * ∑ r, dot (M r) uZ - h)
    refine le_trans (le_of_eq ?_) this
    refine sum_congr rfl fun c _ => ?_
    congr 1
    push_cast
    ring
  calc ((U - h : ℤ) : ℝ) * #(upSet I y x7 U)
      ≤ ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, Φ ((16 * ∑ r, dot (M r) uZ : ℤ)) :=
        s1.trans (s2.le.trans (s3.trans s4))
    _ ≤ ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
          #I * hinge (16 * ∑ r, dot (M r) uZ - h) := sum_le_sum s5
    _ = _ := by rw [mul_sum]

theorem last_mgf (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    ∑ c ∈ I, rr ^ dot c x7 ≤ #I * (1 + 217 / 4 * kap 62) := by
  have hsym : ∑ c ∈ I, rr ^ (-dot c x7) = ∑ c ∈ I, rr ^ dot c x7 := by
    refine sum_nbij' (fun c => -c) (fun c => -c) hI.neg hI.neg (by simp) (by simp) fun c _ => ?_
    have : dot (-c) x7 = -dot c x7 := by simp [dot]
    rw [this]
  have h1 : ∑ c ∈ I, (rr ^ dot c x7 + rr ^ (-dot c x7)) ≤
      ∑ c ∈ I, 2 * (1 + kap 62 * ((dot c x7 : ℤ) : ℝ) ^ 2) :=
    sum_le_sum fun c hc => chord_real 62 (by norm_num) chord62 _
      (by exact_mod_cast abs_dot_le c x7 (hI.sub hc) hx2)
  have h3 : ∑ c ∈ I, 2 * (1 + kap 62 * ((dot c x7 : ℤ) : ℝ) ^ 2) =
      2 * (#I + kap 62 * ∑ c ∈ I, ((dot c x7 : ℤ) : ℝ) ^ 2) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
  rw [sum_add_distrib, hsym, h3] at h1
  have h2 := mul_le_mul_of_nonneg_left (last_sq hI x7 hxs) (kap_nonneg 62)
  linarith

/-- **The Chernoff ceiling for one tail** (`fullrank/retries.md`, "A smaller encoding charge"). -/
theorem second_tail (y : Fin 7 → Fin 128 → ℤ) (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) (U : ℤ) :
    rr ^ U * #(upSet I y x7 U) ≤
      (#(shell 128 31) : ℝ) ^ 7 * #I * (1 + 217 / 4 * kap 62) *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
  have hk := kap_nonneg 32
  have s1 : rr ^ U * #(upSet I y x7 U) ≤
      ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, rr ^ Zrow y x7 a := by
    rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun a ha => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => zpow_nonneg rr_pos.le _)
    exact zpow_le_zpow_right₀ one_le_rr (mem_filter.1 ha).2
  have s2 : ∑ a ∈ (Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I, rr ^ Zrow y x7 a =
      (∏ r, ∑ c ∈ I, rr ^ dot c (y r)) * ∑ c ∈ I, rr ^ dot c x7 := by
    rw [prod_univ_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun M _ => sum_congr rfl fun c _ => ?_
    unfold Zrow
    rw [zpow_add₀ rr_pos.ne', zpow_sum' _ rr_pos.ne']
  have s3 : ∏ r, ∑ c ∈ I, rr ^ dot c (y r) ≤
      ∏ r : Fin 7, (#(shell 128 31) *
        (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128) ^ 31) :=
    Finset.prod_le_prod₀ (fun r _ => sum_nonneg fun c _ => zpow_nonneg rr_pos.le _) fun r _ =>
      (sum_le_sum_of_subset_of_nonneg hI.sub fun c _ _ => zpow_nonneg rr_pos.le _).trans
        (shell_mgf (y r) (hy32 r))
  have ha : ∀ r : Fin 7, 0 ≤ 1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128 := fun r => by
    have : 0 ≤ ∑ i, ((y r i : ℤ) : ℝ) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
    positivity
  have s4 : ∏ r : Fin 7, (#(shell 128 31) *
        (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128) ^ 31) ≤
      (#(shell 128 31) : ℝ) ^ 7 *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
    have h := prod_seven_le _ ha
    have h' : (∑ r : Fin 7, (1 + kap 32 * (∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 128)) / 7 =
        1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 := by
      rw [sum_add_distrib, ← sum_div, ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      push_cast
      ring
    rw [h'] at h
    have h2 := pow_le_pow_left₀ (prod_nonneg fun r _ => ha r) h 31
    rw [show (217 : ℕ) = 7 * 31 by norm_num, pow_mul]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  have s5 := last_mgf hI x7 hx2 hxs
  have hK : 0 ≤ (1 : ℝ) + 217 / 4 * kap 62 := by
    have := kap_nonneg 62
    positivity
  calc rr ^ U * #(upSet I y x7 U)
      ≤ (∏ r, ∑ c ∈ I, rr ^ dot c (y r)) * ∑ c ∈ I, rr ^ dot c x7 := s1.trans s2.le
    _ ≤ ((#(shell 128 31) : ℝ) ^ 7 *
          (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217) *
          (#I * (1 + 217 / 4 * kap 62)) :=
        mul_le_mul (s3.trans s4) s5 (sum_nonneg fun c _ => zpow_nonneg rr_pos.le _)
          (mul_nonneg (by positivity)
            (pow_nonneg (by
              have : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
                sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
              positivity) _))
    _ = _ := by
        generalize (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P
        ring

end Tails

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

/-! ## One coordinate with its offset: the charge of both tails -/

/-- The ceiling of one position (128 coordinates): `encoding_bound(True)`'s `hcap`, rounded up at
`10^-30`. -/
noncomputable def Hc : ℝ := 2310314239391115540403908 / 10 ^ 30

/-- The intercept `c` of the Chernoff ceiling of one position, rounded up at `10^-30`. -/
noncomputable def Cc : ℝ := 74939069741553 / 10 ^ 30

/-- The slope `m = (cosh (32 log r) − 1) / (32² · 7 · 128)`, rounded up at `10^-30`. -/
noncomputable def Mc : ℝ := 323584740045928169205139 / 10 ^ 30

/-- The mask tuples in `I^7 × I` and offsets `v − 32 ∈ [−32, 31]` for which the tested
coordinate leaves `[−2080, 2015]`. -/
def badSet (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) :
    Finset (((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × Fin 64) :=
  {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (Fin 64)) |
    ¬ (-2080 ≤ Zrow y x7 a.1 + ((a.2.val : ℤ) - 32) ∧
      Zrow y x7 a.1 + ((a.2.val : ℤ) - 32) ≤ 2015)}

theorem bad_le (I : Finset (Fin 128 → ℤ)) (y : Fin 7 → Fin 128 → ℤ) (x7 : Fin 128 → ℤ) :
    #(badSet I y x7) ≤ ∑ v ∈ range 64, (#(upSet I y x7 (2048 - (v : ℤ))) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
  unfold badSet
  rw [card_filter, sum_product_right]
  refine (sum_le_sum fun v _ => ?_).trans_eq
    (Fin.sum_univ_eq_sum_range (fun v : ℕ => #(upSet I y x7 (2048 - (v : ℤ))) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) 64)
  rw [← card_filter]
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  rw [mem_filter] at ha
  rw [mem_union]
  unfold upSet
  simp only [mem_filter, Zrow_neg]
  have h := ha.2
  dsimp only at h
  by_cases hc : 2048 - (v.val : ℤ) ≤ Zrow y x7 a
  · exact Or.inl ⟨ha.1, hc⟩
  · refine Or.inr ⟨ha.1, ?_⟩
    omega

theorem lcm61_pos : (0 : ℝ) < lcm61 := by
  unfold lcm61
  norm_num

/-- The seven-row hinge sum at a vertex as a real number. -/
theorem sum_vertex_real :
    ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      (49 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
        48 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) =
      FsumVal / (32 * lcm61) := by
  have h := congrArg (Nat.cast : ℕ → ℝ) sum_vertex
  rw [Nat.cast_sum] at h
  rw [← h, sum_div]
  refine sum_congr rfl fun M hM => ?_
  have hg : ((∑ r, Vn uvec (M r) : ℕ) : ℤ) = ∑ r, dot (M r) uZ + 1792 := by
    rw [Nat.cast_sum]
    have e : ∀ r ∈ (univ : Finset (Fin 7)), ((Vn uvec (M r) : ℕ) : ℤ) = 256 + dot (M r) uZ :=
      fun r _ => by
        rw [Vn_cast uvec uvec_le (M r) (mem_shell.1 (Fintype.mem_piFinset.1 hM r)).1]
        rfl
    rw [sum_congr rfl e, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [Ftot_cast _ _ hg]
  have := lcm61_pos
  field_simp

theorem mass_pow {I : Finset (Fin 128 → ℤ)} (hI : Facts I) :
    (12 * (cardShell : ℝ)) ^ 7 ≤ (25 * (#I : ℝ)) ^ 7 := by
  have h : (12 * (#(shell 128 31) : ℝ)) ≤ 25 * #I := by exact_mod_cast hI.mass
  rw [card_shell_128] at h
  exact pow_le_pow_left₀ (by positivity) h 7

/-- **First ceiling of one coordinate**: at most `Hc / 128`. -/
theorem coord_first {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy : Dominated y) (hyn : Dominated fun r i => -y r i) (x7 : Fin 128 → ℤ)
    (hx2 : ∀ i, |x7 i| ≤ 2) (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc / 128) := by
  have hx2n : ∀ i, |(fun i => -x7 i) i| ≤ 2 := fun i => by
    rw [abs_neg]
    exact hx2 i
  have hxsn : ∑ i, (fun i => -x7 i) i ^ 2 ≤ 224 := by simpa using hxs
  have hb : (#(badSet I y x7) : ℝ) ≤ ∑ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
    have h := (Nat.cast_le (α := ℝ)).2 (bad_le I y x7)
    rw [Nat.cast_sum] at h
    refine h.trans_eq (sum_congr rfl fun v _ => ?_)
    rw [Nat.cast_add]
  have hv : ∀ v ∈ range 64, 48 * 49 * ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) ≤
      #I * ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        (49 * hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) := fun v _ => by
    have h1 := first_tail hI y hy x7 hx2 hxs (2048 - (v : ℤ)) (2000 - (v : ℤ))
    have h2 := first_tail hI (fun r i => -y r i) hyn (fun i => -x7 i) hx2n hxsn
      (2049 + (v : ℤ)) (2000 + (v : ℤ))
    have e1 : (((2048 - (v : ℤ) - (2000 - (v : ℤ)) : ℤ)) : ℝ) = 48 := by
      push_cast
      ring
    have e2 : (((2049 + (v : ℤ) - (2000 + (v : ℤ)) : ℤ)) : ℝ) = 49 := by
      push_cast
      ring
    rw [e1] at h1
    rw [e2] at h2
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    linarith
  have hs := (sum_le_sum hv)
  rw [← mul_sum, ← mul_sum, sum_comm] at hs
  have e3 : ∀ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
      ∑ v ∈ range 64, (49 * hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ)))) =
        49 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 - (v : ℤ))) +
          48 * ∑ v ∈ range 64, hinge (16 * ∑ r, dot (M r) uZ - (2000 + (v : ℤ))) := fun M _ => by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [sum_congr rfl e3, sum_vertex_real] at hs
  have hL := lcm61_pos
  have hi : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have hH : (128 : ℝ) * 25 ^ 7 * FsumVal * 10 ^ 30 ≤
      2310314239391115540403908 * (12 ^ 7 * 64 * 48 * 49 * (32 * lcm61) * (cardShell : ℝ) ^ 7) := by
    exact_mod_cast H_nat
  have hm := mass_pow hI
  have h1 : 48 * 49 * (#(badSet I y x7) : ℝ) * (32 * lcm61) ≤ #I * FsumVal := by
    have h0 : 48 * 49 * (#(badSet I y x7) : ℝ) ≤ #I * (FsumVal / (32 * lcm61)) :=
      (mul_le_mul_of_nonneg_left hb (by norm_num)).trans hs
    have := mul_le_mul_of_nonneg_right h0 (by positivity : (0 : ℝ) ≤ 32 * lcm61)
    have e : (#I : ℝ) * (FsumVal / (32 * lcm61)) * (32 * lcm61) = #I * FsumVal := by
      field_simp
    linarith
  have h2 := mul_le_mul_of_nonneg_left hH hi
  have h3 := mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℝ) ≤ 2310314239391115540403908 * 64 * 48 * 49 * (32 * lcm61) * #I)
  have h4 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 128 * 25 ^ 7 * 10 ^ 30)
  have hK : (0 : ℝ) < 48 * 49 * (32 * lcm61) * (128 * 25 ^ 7 * 10 ^ 30) := by positivity
  refine le_of_mul_le_mul_right ?_ hK
  unfold Hc
  generalize (#(badSet I y x7) : ℝ) = A at *
  generalize (FsumVal : ℝ) = F at *
  generalize (cardShell : ℝ) = s at *
  generalize (lcm61 : ℝ) = Λ at *
  generalize (#I : ℝ) = i at *
  linarith

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

theorem inv_pow_split (n m N : ℕ) (h : n + m = N) :
    (rr ^ n)⁻¹ = (5000 : ℝ) ^ n * 5119 ^ m / 5119 ^ N := by
  subst h
  unfold rr
  rw [div_pow, inv_div, pow_add]
  field_simp

/-- The sum of `r^(-n)` over the 128 thresholds. -/
theorem rsum_eq :
    ∑ v ∈ range 64, ((rr ^ (2048 - (v : ℤ)))⁻¹ + (rr ^ (2049 + (v : ℤ)))⁻¹) =
      (Rn : ℝ) / 5119 ^ 2112 := by
  unfold Rn
  rw [sumTo_eq, Nat.cast_sum, sum_div]
  refine sum_congr rfl fun v hv => ?_
  have hv' := mem_range.1 hv
  have e1 : (2048 - (v : ℤ)) = ((2048 - v : ℕ) : ℤ) := by omega
  have e2 : (2049 + (v : ℤ)) = ((2049 + v : ℕ) : ℤ) := by omega
  rw [e1, e2, zpow_natCast, zpow_natCast, inv_pow_split (2048 - v) (64 + v) 2112 (by omega),
    inv_pow_split (2049 + v) (63 - v) 2112 (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [add_div]

/-- The exact slope is at most `Mc`. -/
theorem slope_le : kap 32 / (7 * 128) ≤ Mc := by
  unfold kap Mc
  rw [cosh_sub_one]
  simp only [Nat.cast_ofNat]
  have h : ((5119 : ℝ) ^ 32 - 5000 ^ 32) ^ 2 * 10 ^ 30 ≤
      323584740045928169205139 * (2 * ((5119 : ℝ) ^ 32 * 5000 ^ 32) * (1024 * 7 * 128)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_sub (Nat.pow_le_pow_left (by norm_num : 5000 ≤ 5119) 32)] using
      (Nat.cast_le (α := ℝ)).2 M_nat
  have hA : (0 : ℝ) < 5119 ^ 32 := by positivity
  have hB : (0 : ℝ) < 5000 ^ 32 := by positivity
  generalize (5119 : ℝ) ^ 32 = A at *
  generalize (5000 : ℝ) ^ 32 = B at *
  rw [div_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

theorem intercept_aux (A B a R : ℝ) (hA : 0 < A) (hB : 0 < B) (ha : 0 < a)
    (h : 128 * 25 ^ 7 * R * (8 * 3844 * (A * B) + 217 * (A - B) ^ 2) * 10 ^ 30 ≤
      74939069741553 * (12 ^ 7 * 64 * a * (8 * 3844 * (A * B)))) :
    (1 + 217 / 4 * ((A - B) ^ 2 / (2 * (A * B)) / (62 : ℝ) ^ 2)) * (R / a) *
      (128 * 25 ^ 7 * 10 ^ 30) ≤ 74939069741553 * (12 ^ 7 * 64) := by
  have e : (1 + 217 / 4 * ((A - B) ^ 2 / (2 * (A * B)) / (62 : ℝ) ^ 2)) * (R / a) *
      (128 * 25 ^ 7 * 10 ^ 30) =
      (128 * 25 ^ 7 * R * (8 * 3844 * (A * B) + 217 * (A - B) ^ 2) * 10 ^ 30) /
        (a * (8 * 3844 * (A * B))) := by
    field_simp
    ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- The exact intercept, with the last-row factor and the sum over the thresholds, against `Cc`. -/
theorem intercept_le :
    (1 + 217 / 4 * kap 62) * ((Rn : ℝ) / 5119 ^ 2112) * (128 * 25 ^ 7 * 10 ^ 30) ≤
      74939069741553 * (12 ^ 7 * 64) := by
  unfold kap
  rw [cosh_sub_one]
  simp only [Nat.cast_ofNat]
  exact intercept_aux _ _ _ _ (by positivity) (by positivity) (by positivity) (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add,
      Nat.cast_sub (Nat.pow_le_pow_left (by norm_num : 5000 ≤ 5119) 62)] using
      (Nat.cast_le (α := ℝ)).2 C_nat)

/-- **Second ceiling of one coordinate**: at most `Cc (1 + Mc e)^217 / 128`, `e` the energy of
the seven rows at the position. -/
theorem coord_second {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2)
    (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 *
      (Cc * (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 / 128) := by
  have hx2n : ∀ i, |(fun i => -x7 i) i| ≤ 2 := fun i => by
    rw [abs_neg]
    exact hx2 i
  have hxsn : ∑ i, (fun i => -x7 i) i ^ 2 ≤ 224 := by simpa using hxs
  have hy32n : ∀ r i, |(fun r i => -y r i) r i| ≤ 32 := fun r i => by
    rw [abs_neg]
    exact hy32 r i
  have en : ∑ r, ∑ i, (((fun r i => -y r i) r i : ℤ) : ℝ) ^ 2 =
      ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_congr rfl fun r _ => sum_congr rfl fun i _ => by push_cast; ring
  have he0 : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
  have hb : (#(badSet I y x7) : ℝ) ≤ ∑ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) := by
    have h := (Nat.cast_le (α := ℝ)).2 (bad_le I y x7)
    rw [Nat.cast_sum] at h
    refine h.trans_eq (sum_congr rfl fun v _ => ?_)
    rw [Nat.cast_add]
  have hk32 := kap_nonneg 32
  have hk62 := kap_nonneg 62
  have hslope := slope_le
  have hM0 : 0 ≤ Mc := le_trans (by positivity) hslope
  have hP : (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 ≤
      (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 :=
    pow_le_pow_left₀ (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right hslope he0]) 217
  have hP0 : 0 ≤ (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 := by
    positivity
  have hv : ∀ v ∈ range 64, ((#(upSet I y x7 (2048 - (v : ℤ))) : ℝ) +
      #(upSet I (fun r i => -y r i) (fun i => -x7 i) (2049 + (v : ℤ)))) ≤
      (#(shell 128 31) : ℝ) ^ 7 * #I * (1 + 217 / 4 * kap 62) *
        (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 *
        ((rr ^ (2048 - (v : ℤ)))⁻¹ + (rr ^ (2049 + (v : ℤ)))⁻¹) := fun v _ => by
    have h1 := second_tail hI y hy32 x7 hx2 hxs (2048 - (v : ℤ))
    have h2 := second_tail hI (fun r i => -y r i) hy32n (fun i => -x7 i) hx2n hxsn
      (2049 + (v : ℤ))
    rw [en] at h2
    rw [mul_comm] at h1 h2
    have g1 := (le_mul_inv_iff₀ (zpow_pos rr_pos (2048 - (v : ℤ)))).2 h1
    have g2 := (le_mul_inv_iff₀ (zpow_pos rr_pos (2049 + (v : ℤ)))).2 h2
    rw [mul_add]
    exact add_le_add g1 g2
  have hs := hb.trans (sum_le_sum hv)
  rw [← mul_sum, rsum_eq, card_shell_128] at hs
  have hW := intercept_le
  have hm := mass_pow hI
  have hi : (0 : ℝ) ≤ #I := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ cardShell := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ (Rn : ℝ) / 5119 ^ 2112 := by positivity
  have hK0 : (0 : ℝ) ≤ 1 + 217 / 4 * kap 62 := by positivity
  have hP'0 := hP0.trans hP
  unfold Cc
  generalize (1 + kap 32 / (7 * 128) * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P at *
  generalize (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P' at *
  generalize (1 + 217 / 4 * kap 62) = K at *
  generalize (Rn : ℝ) / 5119 ^ 2112 = R at *
  generalize (cardShell : ℝ) = s at *
  generalize (#I : ℝ) = i at *
  generalize (#(badSet I y x7) : ℝ) = A at *
  have t1 := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ 128 * 25 ^ 7 * 10 ^ 30)
  have t2 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℝ) ≤ s ^ 7 * i * P)
  have t3 := mul_le_mul_of_nonneg_right hP
    (by positivity : (0 : ℝ) ≤ s ^ 7 * i * (74939069741553 * (12 ^ 7 * 64)))
  have t4 := mul_le_mul_of_nonneg_left hm
    (by positivity : (0 : ℝ) ≤ i * P' * 74939069741553 * 64)
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 128 * 25 ^ 7 * 10 ^ 30)
  linarith

theorem cut_aux (X Y T : ℝ) (hT : 0 < T) (hY : 0 < Y)
    (h : 74939069741553 * X ≤ 2310314239391115540403908 * Y) :
    74939069741553 / T * (X / Y) ≤ 2310314239391115540403908 / T := by
  rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hT]
  have := mul_le_mul_of_nonneg_right h hT.le
  linarith

/-- The chord: the smaller of the two ceilings of a position is at most affine in the energy. -/
theorem chord_min (e : ℝ) (he : 0 ≤ e) :
    min Hc (Cc * (1 + Mc * e) ^ 217) ≤ Cc + (Hc - Cc) * e / 361267 ∧ Cc ≤ Hc := by
  have hM0 : 0 ≤ Mc := le_trans (by have := kap_nonneg 32; positivity) slope_le
  have hC0 : 0 ≤ Cc := by unfold Cc; positivity
  have hcut : Cc * (1 + Mc * 361267) ^ 217 ≤ Hc := by
    have e1 : 1 + Mc * 361267 =
        ((10 : ℝ) ^ 30 + 323584740045928169205139 * 361267) / 10 ^ 30 := by
      unfold Mc
      rw [add_div, div_self (by positivity), div_mul_eq_mul_div]
    rw [e1, div_pow]
    unfold Cc Hc
    exact cut_aux _ _ _ (by positivity) (by positivity) (by
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add] using
        (Nat.cast_le (α := ℝ)).2 cut_nat)
  have hHC : Cc ≤ Hc := by
    refine le_trans ?_ hcut
    have : (1 : ℝ) ≤ (1 + Mc * 361267) ^ 217 :=
      one_le_pow₀ (by linarith [mul_nonneg hM0 (by norm_num : (0 : ℝ) ≤ 361267)])
    have := mul_le_mul_of_nonneg_left this hC0
    linarith
  refine ⟨?_, hHC⟩
  by_cases h : e ≤ 361267
  · refine (min_le_right _ _).trans ?_
    have ht0 : 0 ≤ e / 361267 := by positivity
    have ht1 : e / 361267 ≤ 1 := by
      rw [div_le_one (by norm_num)]
      exact h
    have hc := (convexOn_pow 217).2 (x := (1 : ℝ)) (y := 1 + Mc * 361267)
      (Set.mem_Ici.2 (by norm_num)) (Set.mem_Ici.2 (by positivity))
      (sub_nonneg.2 ht1) ht0 (by ring)
    have e2 : (1 - e / 361267) • (1 : ℝ) + (e / 361267) • (1 + Mc * 361267) = 1 + Mc * e := by
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [e2] at hc
    simp only [smul_eq_mul, one_pow, mul_one] at hc
    have h3 := mul_le_mul_of_nonneg_left hc hC0
    have h4 := mul_le_mul_of_nonneg_left hcut ht0
    generalize (1 + Mc * 361267) ^ 217 = Q at *
    generalize (1 + Mc * e) ^ 217 = P at *
    have e3 : Cc + (Hc - Cc) * e / 361267 = Cc * (1 - e / 361267) + e / 361267 * Hc := by ring
    rw [e3]
    linarith
  · refine (min_le_left _ _).trans ?_
    have h1 : 1 ≤ e / 361267 := by
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hHC)
    have e3 : Cc + (Hc - Cc) * e / 361267 = Cc + (Hc - Cc) * (e / 361267) := by ring
    rw [e3]
    linarith

end Enc

end AkitaOffset

namespace AkitaOffset

namespace Enc

/-! ## All coordinates of one attempt -/

/-- `ε(E)` of `orbit.md`, "Encoding charge", with the constants rounded up at `10^-30`. -/
noncomputable def eps (E : ℝ) : ℝ := min (256 * Hc) (256 * Cc + (Hc - Cc) * E / 361267)

theorem Cc_le_Hc : Cc ≤ Hc := (chord_min 0 le_rfl).2

/-- **Monotonicity in the energy threshold.** -/
theorem eps_mono {E E' : ℝ} (h : E ≤ E') : eps E ≤ eps E' := by
  have hD : 0 ≤ Hc - Cc := sub_nonneg.2 Cc_le_Hc
  refine min_le_min le_rfl ?_
  have := mul_le_mul_of_nonneg_left h hD
  have h2 : (Hc - Cc) * E / 361267 ≤ (Hc - Cc) * E' / 361267 :=
    div_le_div_of_nonneg_right this (by norm_num)
  linarith

/-- **The number of `budget.encoding_bound`**: `ε(E*_4) ≤ 0.000157056` at
`E*_4 = 24,558,997.5`. -/
theorem eps_star : eps (49117995 / 2) ≤ 0.000157056 := by
  refine (min_le_right _ _).trans ?_
  unfold Hc Cc
  norm_num

theorem eps_le_cap (E : ℝ) : eps E ≤ 0.000591441 := by
  refine (min_le_left _ _).trans ?_
  unfold Hc
  norm_num

theorem dominated_neg {y : Fin 7 → Fin 128 → ℤ} (hy : Dominated y) :
    Dominated fun r i => -y r i := by
  intro φ hφ
  have h := sum_rows_congr 31 y (fun r i => -y r i) (fun _ => 1) (fun r p => by simp)
    (fun v => φ ((∑ r, v r : ℤ)))
  exact (le_of_eq h).trans (hy φ hφ)

/-- One coordinate: the chord of the two ceilings, and the first ceiling. -/
theorem coord_chord {I : Finset (Fin 128 → ℤ)} (hI : Facts I) (y : Fin 7 → Fin 128 → ℤ)
    (hy : Dominated y) (hy32 : ∀ r i, |y r i| ≤ 32) (x7 : Fin 128 → ℤ) (hx2 : ∀ i, |x7 i| ≤ 2)
    (hxs : ∑ i, x7 i ^ 2 ≤ 224) :
    (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 *
        ((Cc + (Hc - Cc) * (∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) / 361267) / 128) ∧
      (#(badSet I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc / 128) := by
  have he0 : 0 ≤ ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2 :=
    sum_nonneg fun r _ => sum_nonneg fun i _ => sq_nonneg _
  have h1 := coord_first hI y hy (dominated_neg hy) x7 hx2 hxs
  have h2 := coord_second hI y hy32 x7 hx2 hxs
  have h3 := (chord_min _ he0).1
  refine ⟨?_, h1⟩
  have hK : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 := by positivity
  generalize (1 + Mc * ∑ r, ∑ i, ((y r i : ℤ) : ℝ) ^ 2) ^ 217 = P at h2 h3
  rcases le_total Hc (Cc * P) with h | h
  · rw [min_eq_left h] at h3
    exact h1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by norm_num)) hK)
  · rw [min_eq_right h] at h3
    exact h2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h3 (by norm_num)) hK)

/-- A test of one of the offsets: the count over all offsets and the count over that offset. -/
theorem card_slice {ι S : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq S] (T : Finset S)
    (c : ι) (Q : S → Fin 64 → Prop) [∀ s v, Decidable (Q s v)] :
    #{a ∈ T ×ˢ (univ : Finset (ι → Fin 64)) | Q a.1 (a.2 c)} * 64 =
      #{b ∈ T ×ˢ (univ : Finset (Fin 64)) | Q b.1 b.2} * 64 ^ Fintype.card ι := by
  have h : #({a ∈ T ×ˢ (univ : Finset (ι → Fin 64)) | Q a.1 (a.2 c)} ×ˢ
        (univ : Finset (Fin 64))) =
      #({b ∈ T ×ˢ (univ : Finset (Fin 64)) | Q b.1 b.2} ×ˢ (univ : Finset (ι → Fin 64))) := by
    refine card_nbij' (fun a => ((a.1.1, a.1.2 c), Function.update a.1.2 c a.2))
      (fun b => ((b.1.1, Function.update b.2 c b.1.2), b.2 c)) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_coe, mem_product, mem_filter, mem_univ, and_true] at ha ⊢
      exact ha
    · intro b hb
      simp only [mem_coe, mem_product, mem_filter, mem_univ, and_true, Function.update_self] at hb ⊢
      exact hb
    · intro a _
      simp
    · intro b _
      simp
  rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_fin] at h
  exact h

/-- The mask tuples in `I^7 × I` and offsets of all coordinates for which some tested coordinate
leaves `[−2080, 2015]`. -/
def badAll {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset (Fin 128 → ℤ))
    (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ) :
    Finset (((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (ι → Fin 64)) :=
  {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (ι → Fin 64)) |
    ∃ c, ¬ (-2080 ≤ Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ∧
      Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ≤ 2015)}

theorem mem_badAll_of {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset (Fin 128 → ℤ)}
    {y : ι → Fin 7 → Fin 128 → ℤ} {x7 : ι → Fin 128 → ℤ}
    {a : ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (ι → Fin 64)} (h1 : ∀ r, a.1.1 r ∈ I)
    (h2 : a.1.2 ∈ I) (c : ι) {z : ℤ} (hz : z = Zrow (y c) (x7 c) a.1)
    (hb : ¬ (-2080 ≤ z + (((a.2 c).val : ℤ) - 32) ∧ z + (((a.2 c).val : ℤ) - 32) ≤ 2015)) :
    a ∈ badAll I y x7 := by
  subst hz
  unfold badAll
  rw [mem_filter, mem_product, mem_product, Fintype.mem_piFinset]
  exact ⟨⟨⟨h1, h2⟩, mem_univ _⟩, c, hb⟩

theorem badAll_le {ι : Type*} [Fintype ι] [DecidableEq ι] (I : Finset (Fin 128 → ℤ))
    (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ) :
    #(badAll I y x7) * 64 ≤ 64 ^ Fintype.card ι * ∑ c, #(badSet I (y c) (x7 c)) := by
  have hsub : badAll I y x7 ⊆ (univ : Finset ι).biUnion fun c =>
      {a ∈ ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) ×ˢ (univ : Finset (ι → Fin 64)) |
        ¬ (-2080 ≤ Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ∧
          Zrow (y c) (x7 c) a.1 + (((a.2 c).val : ℤ) - 32) ≤ 2015)} := by
    intro a ha
    unfold badAll at ha
    rw [mem_filter] at ha
    obtain ⟨c, hc⟩ := ha.2
    exact mem_biUnion.2 ⟨c, mem_univ _, mem_filter.2 ⟨ha.1, hc⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  have h2 := Nat.mul_le_mul_right 64 h1
  rw [sum_mul] at h2
  refine h2.trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_comm (64 ^ Fintype.card ι)]
  exact card_slice ((Fintype.piFinset fun _ : Fin 7 => I) ×ˢ I) c
    (fun s v => ¬ (-2080 ≤ Zrow (y c) (x7 c) s + ((v.val : ℤ) - 32) ∧
      Zrow (y c) (x7 c) s + ((v.val : ℤ) - 32) ≤ 2015))

/-- **The encoding charge for masks uniform on `I^8` and uniform offsets**, over `256 · 128`
coordinates whose seven-row energies add up to at most `128 E`. -/
theorem charge_total {ι : Type*} [Fintype ι] [DecidableEq ι] {I : Finset (Fin 128 → ℤ)}
    (hI : Facts I) (y : ι → Fin 7 → Fin 128 → ℤ) (x7 : ι → Fin 128 → ℤ)
    (hy : ∀ c, Dominated (y c)) (hy32 : ∀ c r i, |y c r i| ≤ 32) (hx2 : ∀ c i, |x7 c i| ≤ 2)
    (hxs : ∀ c, ∑ i, x7 c i ^ 2 ≤ 224) (hc : Fintype.card ι = 32768) {E : ℝ}
    (hE : ∑ c, ∑ r, ∑ i, ((y c r i : ℤ) : ℝ) ^ 2 ≤ 128 * E) :
    (#(badAll I y x7) : ℝ) ≤ (#I : ℝ) ^ 8 * (64 : ℝ) ^ Fintype.card ι * eps E := by
  have hn : (Fintype.card ι : ℝ) = 32768 := by rw [hc]; norm_num
  have hK : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 := by positivity
  have hD : 0 ≤ Hc - Cc := sub_nonneg.2 Cc_le_Hc
  have hb : (#(badAll I y x7) : ℝ) * 64 ≤
      (64 : ℝ) ^ Fintype.card ι * ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).2 (badAll_le I y x7)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at h
    exact h
  have hch := fun c => coord_chord hI (y c) (hy c) (hy32 c) (x7 c) (hx2 c) (hxs c)
  have h1 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (256 * Hc) := by
    refine (sum_le_sum fun c _ => (hch c).2).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, hn]
    ring
  have h2 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤
      (#I : ℝ) ^ 8 * 64 * (256 * Cc + (Hc - Cc) * E / 361267) := by
    have h3 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤
        ∑ c, ((#I : ℝ) ^ 8 * 64 * Cc / 128 + (#I : ℝ) ^ 8 * 64 * (Hc - Cc) / (361267 * 128) *
          ∑ r, ∑ i, ((y c r i : ℤ) : ℝ) ^ 2) :=
      sum_le_sum fun c _ => (hch c).1.trans_eq (by ring)
    rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hn, ← mul_sum] at h3
    have h4 := mul_le_mul_of_nonneg_left hE
      (by positivity : (0 : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * (Hc - Cc) / (361267 * 128))
    refine (h3.trans (add_le_add (le_refl _) h4)).trans_eq ?_
    ring
  have h5 : ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) ≤ (#I : ℝ) ^ 8 * 64 * eps E := by
    unfold eps
    rcases le_total (256 * Hc) (256 * Cc + (Hc - Cc) * E / 361267) with h | h
    · rw [min_eq_left h]
      exact h1
    · rw [min_eq_right h]
      exact h2
  have hN : (0 : ℝ) ≤ (64 : ℝ) ^ Fintype.card ι := by positivity
  have h6 := mul_le_mul_of_nonneg_left h5 hN
  generalize (64 : ℝ) ^ Fintype.card ι = N at *
  generalize ∑ c, (#(badSet I (y c) (x7 c)) : ℝ) = S at *
  generalize (#I : ℝ) ^ 8 = J at *
  nlinarith

/-! ## Domination by the vertex for cells that are linear images of bounded digits -/

theorem dot_smul16 (c u : Fin 128 → ℤ) : dot c (fun i => 16 * u i) = 16 * dot c u := by
  unfold dot
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- The coefficient of digit `c` in `Σ_r ⟨M r, A r · l r⟩`. -/
def rowK (A : Fin 7 → Fin 128 → Fin 128 → ℤ) (M : Fin 7 → Fin 128 → ℤ) (c : Fin 7 × Fin 128) :
    ℝ :=
  ∑ i, (M c.1 i : ℝ) * (A c.1 i c.2 : ℝ)

theorem rowK_sum (A : Fin 7 → Fin 128 → Fin 128 → ℤ) (M l : Fin 7 → Fin 128 → ℤ) :
    ∑ c, rowK A M c * ((l c.1 c.2 : ℤ) : ℝ) =
      ((∑ r, dot (M r) (fun i => ∑ n, A r i n * l r n) : ℤ) : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold dot rowK
  push_cast
  refine sum_congr rfl fun r _ => ?_
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring

/-- `orbit.md`, "First ceiling", the convexity step: if the cells are `A r · l r` with digits
`|l| ≤ 16`, and at every vertex `l ∈ {±16}` the cell is `16 uZ` up to a signed permutation, then
the seven rows are dominated by the vertex. -/
theorem dominated_of_matrix (A : Fin 7 → Fin 128 → Fin 128 → ℤ)
    (hA : ∀ l : Fin 7 → Fin 128 → ℤ, (∀ r n, l r n = 16 ∨ l r n = -16) →
      ∀ r, ∃ π : Equiv.Perm (Fin 128), ∀ i, |∑ n, A r i n * l r n| = |16 * uZ (π i)|)
    (l : Fin 7 → Fin 128 → ℤ) (hl : ∀ r n, |l r n| ≤ 16) :
    Dominated fun r i => ∑ n, A r i n * l r n := by
  intro φ hφ
  have hg : ConvexOn ℝ Set.univ fun v : Fin 7 × Fin 128 → ℝ =>
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * v c) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    show ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
        φ (∑ c, rowK A M c * (a • x + b • y) c) ≤
      a • ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * x c) +
        b • ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * y c)
    rw [smul_eq_mul, smul_eq_mul, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun M _ => ?_
    have e : ∑ c, rowK A M c * (a • x + b • y) c =
        a • (∑ c, rowK A M c * x c) + b • ∑ c, rowK A M c * y c := by
      simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply, mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun c _ => by ring
    rw [e]
    exact hφ.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hV : ∀ v : Fin 7 × Fin 128 → ℝ, (∀ c, v c = 16 ∨ v c = -16) →
      ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31, φ (∑ c, rowK A M c * v c) ≤
        ∑ M ∈ Fintype.piFinset fun _ : Fin 7 => shell 128 31,
          φ ((16 * ∑ r, dot (M r) uZ : ℤ)) := by
    intro v hv
    obtain ⟨l', hl', hv'⟩ : ∃ l' : Fin 7 → Fin 128 → ℤ, (∀ r n, l' r n = 16 ∨ l' r n = -16) ∧
        ∀ c : Fin 7 × Fin 128, v c = ((l' c.1 c.2 : ℤ) : ℝ) := by
      refine ⟨fun r n => if v (r, n) = 16 then 16 else -16, fun r n => ?_, fun c => ?_⟩
      · by_cases h : v (r, n) = 16 <;> simp [h]
      · rcases hv c with h | h
        · simp [h]
        · simp [h]
    choose π hπ using hA l' hl'
    have h := sum_rows_congr 31 (fun _ i => 16 * uZ i) (fun r i => ∑ n, A r i n * l' r n) π
      (fun r p => hπ r p) (fun w => φ ((∑ r, w r : ℤ)))
    have e1 : ∀ M : Fin 7 → Fin 128 → ℤ, ∑ c, rowK A M c * v c =
        ((∑ r, dot (M r) (fun i => ∑ n, A r i n * l' r n) : ℤ) : ℝ) := fun M => by
      rw [← rowK_sum]
      exact sum_congr rfl fun c _ => by rw [hv' c]
    refine (le_of_eq (sum_congr rfl fun M _ => by rw [e1 M])).trans ((le_of_eq h).trans ?_)
    refine le_of_eq (sum_congr rfl fun M _ => ?_)
    simp only [dot_smul16, mul_sum]
  have hbox := box_le_of_vertices hg (by norm_num : (0 : ℝ) < 16) hV
    (fun c => ((l c.1 c.2 : ℤ) : ℝ)) (fun c => by
      rw [← Int.cast_abs]
      exact_mod_cast hl c.1 c.2)
  refine le_trans (le_of_eq (sum_congr rfl fun M _ => ?_)) hbox
  rw [rowK_sum]

end Enc

end AkitaOffset

/-! # Restated: `MaskLawExact.lean` -/

/-! # Restated: `Filter.lean` -/

open Finset

namespace AkitaFilter

/-! ## 1. Signed coordinate permutations -/

section Action

variable {d : ℕ} [NeZero d]

/-- The coefficient of `X^m` of `c` read modulo `X^d + 1`: `X^(m + d) = -X^m`. -/
def nega (c : Fin d → ℤ) (m : ℕ) : ℤ :=
  (-1) ^ (m / d) * c ⟨m % d, Nat.mod_lt _ (NeZero.pos d)⟩

/-- The map `c(X) ↦ X^v' c(X^u') mod X^d + 1`, written through its inverse substitution: entry
`i` of the image is the coefficient of `X^(u i + v)` of `c`. As `(u, v)` ranges over odd `u` and
all `v`, these are all the maps `c(X) ↦ X^v' c(X^u')` with `u'` odd (`proof.md`, "Why the outer
family is exactly isotropic"). -/
def act (u v : ℕ) (c : Fin d → ℤ) : Fin d → ℤ := fun i => nega c (u * i + v)

/-- The position that `act u v` reads at entry `i`. -/
def perm (u v : ℕ) (i : Fin d) : Fin d := ⟨(u * i + v) % d, Nat.mod_lt _ (NeZero.pos d)⟩

theorem act_apply (u v : ℕ) (c : Fin d → ℤ) (i : Fin d) :
    act u v c i = (-1) ^ ((u * i + v) / d) * c (perm u v i) := rfl

theorem nega_add_mul (c : Fin d → ℤ) (m n : ℕ) : nega c (m + n * d) = (-1) ^ n * nega c m := by
  have hd : 0 < d := NeZero.pos d
  unfold nega
  have h1 : (m + n * d) / d = m / d + n := Nat.add_mul_div_right m n hd
  have h2 : (m + n * d) % d = m % d := Nat.add_mul_mod_self_right m n d
  simp only [h1, h2, pow_add]
  ring

theorem nega_of_lt (c : Fin d → ℤ) (i : Fin d) : nega c i = c i := by
  unfold nega
  have h1 : (i : ℕ) / d = 0 := Nat.div_eq_of_lt i.2
  have h2 : (⟨(i : ℕ) % d, Nat.mod_lt _ (NeZero.pos d)⟩ : Fin d) = i :=
    Fin.ext (Nat.mod_eq_of_lt i.2)
  rw [h1, h2]
  simp

theorem perm_bijective (u v : ℕ) (hu : Nat.Coprime u d) :
    Function.Bijective (perm (d := d) u v) := by
  refine Finite.injective_iff_bijective.1 fun i j h => ?_
  have h' : (u * i + v) % d = (u * j + v) % d := congrArg Fin.val h
  have h1 : u * i ≡ u * j [MOD d] := Nat.ModEq.add_right_cancel' v h'
  have h2 : (i : ℕ) ≡ j [MOD d] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.coprime_comm.1 hu) h1
  refine Fin.ext ?_
  rw [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at h2
  exact h2

theorem act_injective (u v : ℕ) (hu : Nat.Coprime u d) :
    Function.Injective (act (d := d) u v) := by
  intro c c' h
  funext j
  obtain ⟨i, rfl⟩ := (perm_bijective u v hu).2 j
  have hi := congrFun h i
  rw [act_apply, act_apply] at hi
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) hi

/-- A sum of an even function of the entries is unchanged. -/
theorem sum_comp_act {M : Type*} [AddCommMonoid M] (φ : ℤ → M) (hφ : ∀ x, φ (-x) = φ x)
    (u v : ℕ) (hu : Nat.Coprime u d) (c : Fin d → ℤ) :
    ∑ i, φ (act u v c i) = ∑ i, φ (c i) := by
  have h (i : Fin d) : φ (act u v c i) = φ (c (perm u v i)) := by
    rw [act_apply]
    rcases neg_one_pow_eq_or ℤ ((u * i + v) / d) with h | h <;> simp [h, hφ]
  simp_rw [h]
  exact (perm_bijective u v hu).sum_comp fun j => φ (c j)

/-- The value of `c` at `ω`. -/
noncomputable def eval (c : Fin d → ℤ) (ω : ℂ) : ℂ := ∑ i : Fin d, (c i : ℂ) * ω ^ (i : ℕ)

theorem nega_mul_pow (c : Fin d → ℤ) {ω : ℂ} (hω : ω ^ d = -1) (m : ℕ) :
    (nega c m : ℂ) * ω ^ m =
      (c ⟨m % d, Nat.mod_lt _ (NeZero.pos d)⟩ : ℂ) * ω ^ (m % d) := by
  have hm : ω ^ m = (-1) ^ (m / d) * ω ^ (m % d) := by
    conv_lhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hω]
  have hs : ((-1 : ℂ) ^ (m / d)) * (-1) ^ (m / d) = 1 := by
    rw [← mul_pow]
    norm_num
  unfold nega
  rw [hm]
  push_cast
  linear_combination (c ⟨m % d, Nat.mod_lt _ (NeZero.pos d)⟩ : ℂ) * ω ^ (m % d) * hs

/-- Odd substitution permutes the roots of `X^d + 1`, and the monomial factor is a root of
unity: `ω'^v · (act u v c)(ω) = c(ω')` with `ω = ω'^u`. -/
theorem eval_act (u v : ℕ) (hu : Nat.Coprime u (2 * d)) (c : Fin d → ℤ) {ω : ℂ}
    (hω : ω ^ d = -1) :
    ∃ ω' : ℂ, ω' ^ d = -1 ∧ ω' ^ v * eval (act u v c) ω = eval c ω' := by
  have hd : 0 < d := NeZero.pos d
  obtain ⟨u', -, hu'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu (by omega)
  have key : u * u' = 2 * d * (u * u' / (2 * d)) + 1 := by
    conv_lhs => rw [← Nat.div_add_mod (u * u') (2 * d), hu']
  have hodd : Odd u' := by
    have : Odd (u * u') := by
      rw [key]
      exact ⟨d * (u * u' / (2 * d)), by ring⟩
    exact (Nat.odd_mul.1 this).2
  have h2d : ω ^ (2 * d) = 1 := by
    rw [mul_comm, pow_mul, hω]
    norm_num
  refine ⟨ω ^ u', ?_, ?_⟩
  · rw [← pow_mul, mul_comm, pow_mul, hω, hodd.neg_one_pow]
  · have hback : (ω ^ u') ^ u = ω := by
      rw [← pow_mul, mul_comm, key, pow_add, pow_mul, h2d]
      simp
    have hω' : (ω ^ u') ^ d = -1 := by
      rw [← pow_mul, mul_comm, pow_mul, hω, hodd.neg_one_pow]
    unfold eval
    rw [mul_sum]
    have hterm (i : Fin d) : (ω ^ u') ^ v * ((act u v c i : ℂ) * ω ^ (i : ℕ)) =
        (c (perm u v i) : ℂ) * (ω ^ u') ^ ((perm u v i : Fin d) : ℕ) := by
      have h := nega_mul_pow c hω' (u * i + v)
      have hpow : (ω ^ u') ^ (u * i + v) = ω ^ (i : ℕ) * (ω ^ u') ^ v := by
        rw [pow_add, pow_mul, hback]
      rw [hpow] at h
      refine Eq.trans ?_ h
      unfold act
      ring
    simp_rw [hterm]
    exact (perm_bijective u v hu.coprime_mul_left_right).sum_comp
      fun j => (c j : ℂ) * (ω ^ u') ^ (j : ℕ)

theorem norm_eq_one_of_pow_eq_neg_one {ω : ℂ} (hω : ω ^ d = -1) : ‖ω‖ = 1 := by
  have h : ‖ω‖ ^ d = 1 := by rw [← norm_pow, hω]; simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne d)).1 h

/-- The spectrum of the image is a rearrangement of the spectrum of `c`. -/
theorem norm_eval_act (u v : ℕ) (hu : Nat.Coprime u (2 * d)) (c : Fin d → ℤ) {ω : ℂ}
    (hω : ω ^ d = -1) : ∃ ω' : ℂ, ω' ^ d = -1 ∧ ‖eval (act u v c) ω‖ = ‖eval c ω'‖ := by
  obtain ⟨ω', hω', h⟩ := eval_act u v hu c hω
  refine ⟨ω', hω', ?_⟩
  rw [← h, norm_mul, norm_pow, norm_eq_one_of_pow_eq_neg_one hω', one_pow, one_mul]

end Action

/-! ## 2. Isotropy of invariant families -/

section Isotropy

variable {d : ℕ} [NeZero d]

/-- A finite family of vectors closed under every map `c(X) ↦ X^v c(X^u)`, `u` odd. -/
def Invariant (S : Finset (Fin d → ℤ)) : Prop :=
  ∀ u v : ℕ, Nat.Coprime u (2 * d) → ∀ c ∈ S, act u v c ∈ S

theorem Invariant.image_eq {S : Finset (Fin d → ℤ)} (hS : Invariant S) (u v : ℕ)
    (hu : Nat.Coprime u (2 * d)) : S.image (act u v) = S := by
  refine eq_of_subset_of_card_le (fun c hc => ?_) ?_
  · obtain ⟨c', hc', rfl⟩ := mem_image.1 hc
    exact hS u v hu c' hc'
  · rw [card_image_of_injective _ (act_injective u v hu.coprime_mul_left_right)]

/-- Summation over an invariant family is unchanged by the action. -/
theorem Invariant.sum_comp {S : Finset (Fin d → ℤ)} (hS : Invariant S) {M : Type*}
    [AddCommMonoid M] (u v : ℕ) (hu : Nat.Coprime u (2 * d)) (F : (Fin d → ℤ) → M) :
    ∑ c ∈ S, F (act u v c) = ∑ c ∈ S, F c := by
  conv_rhs => rw [← hS.image_eq u v hu]
  rw [sum_image fun a _ b _ h => act_injective u v hu.coprime_mul_left_right h]

/-- Mean zero: `c ↦ -c` is the map `X^d`. -/
theorem sum_coord_eq_zero {S : Finset (Fin d → ℤ)} (hS : Invariant S) (i : Fin d) :
    ∑ c ∈ S, c i = 0 := by
  have h := hS.sum_comp 1 d (Nat.coprime_one_left _) fun c => c i
  have hneg (c : Fin d → ℤ) : act 1 d c i = -c i := by
    unfold act
    have := nega_add_mul c i 1
    rw [nega_of_lt] at this
    simpa using this
  simp_rw [hneg, sum_neg_distrib] at h
  omega

/-- Monomial shifts equate the diagonal second moments. -/
theorem sum_sq_eq {S : Finset (Fin d → ℤ)} (hS : Invariant S) (i j : Fin d) :
    ∑ c ∈ S, c i ^ 2 = ∑ c ∈ S, c j ^ 2 := by
  have h := hS.sum_comp 1 (j + (d - i)) (Nat.coprime_one_left _) fun c => c i ^ 2
  have hsh (c : Fin d → ℤ) : act 1 (j + (d - i)) c i = -c j := by
    unfold act
    have h1 : 1 * (i : ℕ) + ((j : ℕ) + (d - i)) = j + 1 * d := by
      have := i.2
      omega
    have := nega_add_mul c j 1
    rw [nega_of_lt] at this
    rw [h1]
    simpa using this
  simp_rw [hsh, neg_sq] at h
  exact h.symm

/-- The trace: `d` times a diagonal second moment is the total energy. -/
theorem card_mul_sum_sq {S : Finset (Fin d → ℤ)} (hS : Invariant S) {w : ℤ}
    (hw : ∀ c ∈ S, ∑ i, c i ^ 2 = w) (i : Fin d) :
    (d : ℤ) * ∑ c ∈ S, c i ^ 2 = #S * w := by
  have h1 : ∑ j : Fin d, ∑ c ∈ S, c j ^ 2 = (d : ℤ) * ∑ c ∈ S, c i ^ 2 := by
    rw [sum_congr rfl fun j _ => sum_sq_eq hS j i]
    simp
  rw [← h1, sum_comm, sum_congr rfl hw]
  simp

end Isotropy

section PowerOfTwo

variable {d : ℕ} [NeZero d] {e : ℕ}

/-- For `i ≠ j` the map with `u = 1 + d/g`, `g = gcd(d, j - i)`, fixes entry `i` and negates
entry `j` (`proof.md`). This needs `d` to be a power of two. -/
theorem sum_mul_eq_zero (hd : d = 2 ^ e) {S : Finset (Fin d → ℤ)} (hS : Invariant S)
    {i j : Fin d} (hij : i ≠ j) : ∑ c ∈ S, c i * c j = 0 := by
  subst hd
  wlog hlt : (i : ℕ) < j generalizing i j
  · have hji : (j : ℕ) < i := by
      rcases Nat.lt_trichotomy (i : ℕ) j with h | h | h
      · exact absurd h hlt
      · exact absurd (Fin.ext h) hij
      · exact h
    rw [sum_congr rfl fun c _ => mul_comm (c i) (c j)]
    exact this hij.symm hji
  obtain ⟨a, o, ho, hao⟩ := Nat.exists_eq_two_pow_mul_odd (n := (j : ℕ) - i) (by omega)
  have ha : a < e := by
    by_contra hcon
    have h1 : 2 ^ e ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ a ≤ (j : ℕ) - i := by
      rw [hao]
      exact Nat.le_mul_of_pos_right _ ho.pos
    have := j.2
    omega
  set p := 2 ^ (e - a) with hp
  have hpD : p * 2 ^ a = 2 ^ e := by
    rw [hp, ← pow_add]
    congr 1
    omega
  have hple : p ≤ 2 ^ e := by
    rw [← hpD]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have hcop : Nat.Coprime (1 + p) (2 * 2 ^ e) := by
    have hodd : Odd (1 + p) := by
      rw [hp]
      have : Even (2 ^ (e - a)) := (Nat.even_pow' (by omega)).2 even_two
      exact this.one_add
    have h2 : Nat.Coprime (1 + p) 2 := Nat.coprime_two_right.2 hodd
    rw [← pow_succ']
    exact Nat.Coprime.pow_right _ h2
  set v := (2 * 2 ^ e - p) * (i : ℕ) with hv
  have hsum : 2 * 2 ^ e - p + p = 2 * 2 ^ e := by omega
  have hi (c : Fin (2 ^ e) → ℤ) : act (1 + p) v c i = c i := by
    unfold act
    have h1 : (1 + p) * (i : ℕ) + v = i + (2 * i) * 2 ^ e := by
      rw [hv]
      calc (1 + p) * (i : ℕ) + (2 * 2 ^ e - p) * i = i + (2 * 2 ^ e - p + p) * i := by ring
        _ = i + (2 * i) * 2 ^ e := by rw [hsum]; ring
    rw [h1, nega_add_mul, nega_of_lt]
    simp
  have hj (c : Fin (2 ^ e) → ℤ) : act (1 + p) v c j = -c j := by
    unfold act
    have hjt : (j : ℕ) = i + (2 ^ a * o) := by omega
    have h1 : (1 + p) * (j : ℕ) + v = j + (o + 2 * i) * 2 ^ e := by
      rw [hv]
      calc (1 + p) * (j : ℕ) + (2 * 2 ^ e - p) * i
          = (1 + p) * (i + 2 ^ a * o) + (2 * 2 ^ e - p) * i := by rw [hjt]
        _ = i + 2 ^ a * o + (p * 2 ^ a) * o + (2 * 2 ^ e - p + p) * i := by ring
        _ = i + 2 ^ a * o + 2 ^ e * o + (2 * 2 ^ e) * i := by rw [hpD, hsum]
        _ = (i + 2 ^ a * o) + (o + 2 * i) * 2 ^ e := by ring
        _ = j + (o + 2 * i) * 2 ^ e := by rw [← hjt]
    have hodd : Odd (o + 2 * (i : ℕ)) := ho.add_even (even_two_mul _)
    rw [h1, nega_add_mul, nega_of_lt, hodd.neg_one_pow]
    simp
  have h := hS.sum_comp (1 + p) v hcop fun c => c i * c j
  simp_rw [hi, hj, mul_neg, sum_neg_distrib] at h
  omega

/-- **Isotropy.** The second-moment matrix of an invariant family of constant energy `w` in
dimension `d = 2^e` is `(w/d)·Id`: for every direction `x`, the sum of `⟨c, x⟩²` over the family
is `#S · (w/d) · ‖x‖²`. -/
theorem sum_sq_linear (hd : d = 2 ^ e) {S : Finset (Fin d → ℤ)} (hS : Invariant S) {w : ℤ}
    (hw : ∀ c ∈ S, ∑ i, c i ^ 2 = w) (x : Fin d → ℝ) :
    ∑ c ∈ S, (∑ i, x i * (c i : ℝ)) ^ 2 = #S * ((w : ℝ) / d) * ∑ i, x i ^ 2 := by
  have hexp (c : Fin d → ℤ) : (∑ i, x i * (c i : ℝ)) ^ 2 =
      ∑ i, ∑ j, (x i * x j) * ((c i * c j : ℤ) : ℝ) := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp_rw [hexp]
  rw [sum_comm]
  have hrow (i : Fin d) : ∑ c ∈ S, ∑ j, (x i * x j) * ((c i * c j : ℤ) : ℝ) =
      x i ^ 2 * (#S * ((w : ℝ) / d)) := by
    rw [sum_comm]
    simp_rw [← mul_sum, ← Int.cast_sum]
    rw [sum_eq_single i]
    · have h := card_mul_sum_sq hS hw i
      have hsq : ∑ c ∈ S, c i * c i = ∑ c ∈ S, c i ^ 2 :=
        sum_congr rfl fun c _ => (sq (c i)).symm
      rw [hsq]
      have h' : (d : ℝ) * ((∑ c ∈ S, c i ^ 2 : ℤ) : ℝ) = #S * (w : ℝ) := by
        exact_mod_cast h
      generalize ((∑ c ∈ S, c i ^ 2 : ℤ) : ℝ) = T at h' ⊢
      have hne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
      field_simp
      linear_combination x i ^ 2 * h'
    · intro j _ hji
      rw [sum_mul_eq_zero hd hS (Ne.symm hji)]
      simp
    · simp
  rw [sum_congr rfl fun i _ => hrow i, ← sum_mul]
  ring

end PowerOfTwo

/-! ## 3. The shell and its spectral level sets -/

section Shell

variable {d : ℕ} [NeZero d]

/-- A signed `w`-subset of the `d` positions: entries in `{0, 1, -1}`, exactly `w` nonzero. -/
def IsShell (w : ℕ) (c : Fin d → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #{i | c i ≠ 0} = w

instance (w : ℕ) : DecidablePred (IsShell (d := d) w) := fun c => by
  unfold IsShell
  infer_instance

/-- The full shell of signed `w`-subsets. -/
def shell (d w : ℕ) [NeZero d] : Finset (Fin d → ℤ) :=
  {c ∈ Fintype.piFinset fun _ : Fin d => ({0, 1, -1} : Finset ℤ) | IsShell w c}

theorem mem_shell {w : ℕ} {c : Fin d → ℤ} : c ∈ shell d w ↔ IsShell w c := by
  unfold shell
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => ?_, h⟩⟩
  simpa using h.1 i

theorem IsShell.act {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) (u v : ℕ)
    (hu : Nat.Coprime u d) : IsShell w (act u v c) := by
  refine ⟨fun i => ?_, ?_⟩
  · rw [act_apply]
    rcases neg_one_pow_eq_or ℤ ((u * i + v) / d) with h | h <;>
      rcases hc.1 (perm u v i) with h' | h' | h' <;> simp [h, h']
  · have h := sum_comp_act (fun x : ℤ => if x ≠ 0 then 1 else 0) (by simp) u v hu c
    rw [← hc.2, card_filter, card_filter]
    exact h

omit [NeZero d] in
theorem IsShell.energy {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) : ∑ i, c i ^ 2 = (w : ℤ) := by
  rw [← hc.2, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  rcases hc.1 i with h | h | h <;> simp [h]

/-- The odd `2d`-th root of unity `exp(iπ(2k+1)/d)`. -/
noncomputable def oddRoot (d : ℕ) (k : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (2 * k + 1) / d)

theorem oddRoot_pow (k : ℕ) : oddRoot d k ^ d = -1 := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  unfold oddRoot
  rw [← Complex.exp_nat_mul]
  have h : (d : ℂ) * (Real.pi * Complex.I * (2 * k + 1) / d) =
      Real.pi * Complex.I + k * (2 * Real.pi * Complex.I) := by
    field_simp
    ring
  rw [h, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_nat_mul_two_pi_mul_I]
  simp

/-- The roots of `X^d + 1` are exactly the `d` odd `2d`-th roots of unity. -/
theorem exists_oddRoot {ω : ℂ} (hω : ω ^ d = -1) : ∃ k < d, oddRoot d k = ω := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h0 : oddRoot d 0 ≠ 0 := Complex.exp_ne_zero _
  have hω0 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow (NeZero.ne d)] at hω
    norm_num at hω
  have hq : (Units.mk0 (ω / oddRoot d 0) (div_ne_zero hω0 h0)) ∈ rootsOfUnity d ℂ := by
    rw [_root_.mem_rootsOfUnity, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one,
      Units.val_mk0, div_pow, hω, oddRoot_pow]
    norm_num
  obtain ⟨k, hk, h⟩ := (Complex.mem_rootsOfUnity d _).1 hq
  refine ⟨k, hk, ?_⟩
  rw [Units.val_mk0] at h
  have hω' : ω = Complex.exp (2 * Real.pi * Complex.I * (k / d)) * oddRoot d 0 := by
    rw [h, div_mul_cancel₀ _ h0]
  rw [hω']
  unfold oddRoot
  rw [← Complex.exp_add]
  congr 1
  field_simp
  push_cast
  ring

/-- A condition on every modulus `|c(ω)|`, `ω` a root of `X^d + 1`. -/
def Spectral (p : ℝ → Prop) (c : Fin d → ℤ) : Prop := ∀ ω : ℂ, ω ^ d = -1 → p ‖eval c ω‖

theorem spectral_iff (p : ℝ → Prop) (c : Fin d → ℤ) :
    Spectral p c ↔ ∀ k : Fin d, p ‖eval c (oddRoot d k)‖ := by
  refine ⟨fun h k => h _ (oddRoot_pow k), fun h ω hω => ?_⟩
  obtain ⟨k, hk, rfl⟩ := exists_oddRoot hω
  exact h ⟨k, hk⟩

theorem Spectral.act {p : ℝ → Prop} {c : Fin d → ℤ} (hc : Spectral p c) (u v : ℕ)
    (hu : Nat.Coprime u (2 * d)) : Spectral p (act u v c) := by
  intro ω hω
  obtain ⟨ω', hω', h⟩ := norm_eval_act u v hu c hω
  rw [h]
  exact hc ω' hω'

/-- The operator norm `ρ(c) = max_k |c(exp(iπ(2k+1)/d))|` of Appendix H. -/
noncomputable def rho (c : Fin d → ℤ) : ℝ :=
  univ.sup' (univ_nonempty_iff.2 ⟨⟨0, NeZero.pos d⟩⟩) fun k : Fin d => ‖eval c (oddRoot d k)‖

theorem rho_lt_iff (c : Fin d → ℤ) (t : ℝ) : rho c < t ↔ Spectral (· < t) c := by
  unfold rho
  rw [sup'_lt_iff, spectral_iff]
  simp

theorem rho_le_iff (c : Fin d → ℤ) (t : ℝ) : rho c ≤ t ↔ Spectral (· ≤ t) c := by
  unfold rho
  rw [sup'_le_iff, spectral_iff]
  simp

/-- The shell elements whose whole spectrum satisfies `p`. -/
noncomputable def level (d w : ℕ) [NeZero d] (p : ℝ → Prop) : Finset (Fin d → ℤ) :=
  @Finset.filter _ (Spectral p) (Classical.decPred _) (shell d w)

theorem mem_level {w : ℕ} {p : ℝ → Prop} {c : Fin d → ℤ} :
    c ∈ level d w p ↔ IsShell w c ∧ Spectral p c := by
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans (and_congr_left fun _ => mem_shell)

/-- **Invariance of the filter.** Every spectral level set of the shell is closed under the
signed coordinate permutations, with a strict or a weak threshold, and with no assumption on the
rounded filter. -/
theorem level_invariant (w : ℕ) (p : ℝ → Prop) : Invariant (level d w p) := by
  intro u v hu c hc
  rw [mem_level] at hc ⊢
  exact ⟨hc.1.act u v hu.coprime_mul_left_right, hc.2.act u v hu⟩

theorem level_energy {w : ℕ} {p : ℝ → Prop} (c : Fin d → ℤ) (hc : c ∈ level d w p) :
    ∑ i, c i ^ 2 = (w : ℤ) := (mem_level.1 hc).1.energy

/-- The inner set `{c : ρ(c) < t}` of the shell. -/
noncomputable def inner (d w : ℕ) [NeZero d] (t : ℝ) : Finset (Fin d → ℤ) := level d w (· < t)

/-- The outer set `{c : ρ(c) ≤ t}` of the shell. -/
noncomputable def outer (d w : ℕ) [NeZero d] (t : ℝ) : Finset (Fin d → ℤ) := level d w (· ≤ t)

theorem mem_inner {w : ℕ} {t : ℝ} {c : Fin d → ℤ} : c ∈ inner d w t ↔ IsShell w c ∧ rho c < t := by
  rw [inner, mem_level, rho_lt_iff]

theorem mem_outer {w : ℕ} {t : ℝ} {c : Fin d → ℤ} : c ∈ outer d w t ↔ IsShell w c ∧ rho c ≤ t := by
  rw [outer, mem_level, rho_le_iff]

theorem inner_subset_outer {w : ℕ} {s t : ℝ} (h : s ≤ t) : inner d w s ⊆ outer d w t := by
  intro c hc
  rw [mem_inner] at hc
  rw [mem_outer]
  exact ⟨hc.1, (hc.2.trans_le h).le⟩

/-- Isotropy of an inner set in dimension `d = 2^e`: second-moment matrix `(w/d)·Id`. -/
theorem inner_second_moment {e : ℕ} (hd : d = 2 ^ e) (w : ℕ) (t : ℝ) (x : Fin d → ℝ) :
    ∑ c ∈ inner d w t, (∑ i, x i * (c i : ℝ)) ^ 2 =
      #(inner d w t) * ((w : ℝ) / d) * ∑ i, x i ^ 2 := by
  have h := sum_sq_linear hd (level_invariant w (· < t)) (w := w) (fun c hc => level_energy c hc) x
  rw [Int.cast_natCast] at h
  exact h

theorem inner_mean (w : ℕ) (t : ℝ) (i : Fin d) : ∑ c ∈ inner d w t, c i = 0 :=
  sum_coord_eq_zero (level_invariant w (· < t)) i

theorem inner_cross {e : ℕ} (hd : d = 2 ^ e) (w : ℕ) (t : ℝ) {i j : Fin d} (hij : i ≠ j) :
    ∑ c ∈ inner d w t, c i * c j = 0 :=
  sum_mul_eq_zero hd (level_invariant w (· < t)) hij

theorem inner_diag (w : ℕ) (t : ℝ) (i : Fin d) :
    (d : ℤ) * ∑ c ∈ inner d w t, c i ^ 2 = #(inner d w t) * w :=
  card_mul_sum_sq (level_invariant w (· < t)) (fun c hc => level_energy c hc) i

end Shell

/-! ## 4. The filter at L4, L5 and T: `d = 128`, weight 31, threshold 13 -/

section Akita

variable {d : ℕ} [NeZero d]

/-- The inner threshold `13 - 351·2^-48` of `orbit.md`. -/
noncomputable def innerRadius : ℝ := 13 - 351 / 2 ^ 48

/-- The inner set `I` of `orbit.md`: the signed 31-subsets with `ρ < 13 - 351·2^-48`. The
statements below take `d` with a hypothesis `d = 128`, so that they apply to whichever instance
of `NeZero 128` a caller has: unifying two instance terms at the literal 128 exceeds the
elaborator's recursion limit. -/
noncomputable def innerSet (d : ℕ) [NeZero d] : Finset (Fin d → ℤ) := inner d 31 innerRadius

/-- The outer set `O`: the signed 31-subsets with `ρ ≤ 13`. -/
noncomputable def outerSet (d : ℕ) [NeZero d] : Finset (Fin d → ℤ) := outer d 31 13

/-- **Trust boundary.** The hypothesis on the code: the set `A` of signed vectors that the
integer operator-norm predicate accepts lies between the two level sets,
`{ρ < 13 - 351·2^-48} ⊆ A ⊆ {ρ ≤ 13}` (`proof.md`, "Why the paper's inputs satisfy the
assumptions"). Lean does not see the code; this is premise 26 of `PLAN.md`. -/
structure Sandwich (A : Finset (Fin d → ℤ)) : Prop where
  inner_subset : innerSet d ⊆ A
  subset_outer : A ⊆ outerSet d

theorem innerSet_subset_outerSet : innerSet d ⊆ outerSet d :=
  inner_subset_outer (by unfold innerRadius; norm_num)

/-- **Isotropy on `I`** (`orbit.md` line 16): the law uniform on `I` has second-moment matrix
exactly `(31/128)·Id`. -/
theorem innerSet_second_moment (hd : d = 128) (x : Fin d → ℝ) :
    ∑ c ∈ innerSet d, (∑ i, x i * (c i : ℝ)) ^ 2 = #(innerSet d) * (31 / 128) * ∑ i, x i ^ 2 := by
  have h := inner_second_moment (d := d) (e := 7) (by rw [hd]; norm_num) 31 innerRadius x
  rw [show ((31 : ℕ) : ℝ) = 31 by norm_num, show (d : ℝ) = 128 by rw [hd]; norm_num] at h
  exact h

/-- The law uniform on `I` has mean zero. -/
theorem innerSet_mean (i : Fin d) : ∑ c ∈ innerSet d, c i = 0 :=
  inner_mean 31 innerRadius i

/-- Entry form of the isotropy: distinct coordinates are uncorrelated on `I`. -/
theorem innerSet_cross (hd : d = 128) {i j : Fin d} (hij : i ≠ j) :
    ∑ c ∈ innerSet d, c i * c j = 0 :=
  inner_cross (e := 7) (by rw [hd]; norm_num) 31 innerRadius hij

/-- Entry form of the isotropy: `128 · Σ_I c_i² = 31 · #I`. -/
theorem innerSet_diag (hd : d = 128) (i : Fin d) :
    128 * ∑ c ∈ innerSet d, c i ^ 2 = #(innerSet d) * 31 := by
  have h := inner_diag 31 innerRadius i
  rw [show (d : ℤ) = 128 by rw [hd]; norm_num] at h
  unfold innerSet
  exact_mod_cast h

end Akita

/-! ## 5. Counting: the size of the shell and the pool run-out -/

section Counting

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]

omit [DecidableEq α] in
theorem card_piFinset_ite (P Q : Finset α) (T : Finset ι) :
    #(Fintype.piFinset fun i => if i ∈ T then P else Q) =
      #P ^ #T * #Q ^ (Fintype.card ι - #T) := by
  rw [Fintype.card_piFinset]
  have h (i : ι) : #(if i ∈ T then P else Q) = if i ∈ T then #P else #Q := by split <;> rfl
  simp_rw [h]
  rw [prod_ite, prod_const, prod_const]
  have h1 : ({i | i ∈ T} : Finset ι) = T := by ext i; simp
  have h2 : #({i | i ∉ T} : Finset ι) = Fintype.card ι - #T := by
    rw [← card_compl]
    congr 1
    ext i
    simp
  rw [h1, h2]

/-- The functions into `P ∪ Q` whose `P`-positions are exactly `T`. -/
theorem filter_count_fiber (P Q : Finset α) (hPQ : Disjoint P Q) {j : ℕ} {T : Finset ι}
    (hT : T ∈ powersetCard j (univ : Finset ι)) :
    {f ∈ ({f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}) |
      ({i | f i ∈ P} : Finset ι) = T} = Fintype.piFinset fun i => if i ∈ T then P else Q := by
  have hTc : #T = j := (mem_powersetCard.1 hT).2
  subst hTc
  ext f
  simp only [mem_filter, Fintype.mem_piFinset, mem_union]
  constructor
  · rintro ⟨⟨hf, -⟩, hT'⟩ i
    by_cases hi : i ∈ T
    · simp only [hi, ↓reduceIte]
      rw [← hT'] at hi
      exact (mem_filter.1 hi).2
    · simp only [hi, ↓reduceIte]
      rcases hf i with h | h
      · exact absurd (hT' ▸ mem_filter.2 ⟨mem_univ i, h⟩) hi
      · exact h
  · intro h
    have hT' : ({i | f i ∈ P} : Finset ι) = T := by
      ext i
      rw [mem_filter]
      have hi' := h i
      by_cases hi : i ∈ T
      · simp only [hi, ↓reduceIte] at hi'
        simp [hi', hi]
      · simp only [hi, ↓reduceIte] at hi'
        simp only [mem_univ, true_and, hi, iff_false]
        exact fun hP => disjoint_left.1 hPQ hP hi'
    refine ⟨⟨fun i => ?_, by rw [hT']⟩, hT'⟩
    have hi' := h i
    split at hi'
    · exact Or.inl hi'
    · exact Or.inr hi'

theorem filter_count_maps (P Q : Finset α) (j : ℕ) :
    ∀ f ∈ ({f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}),
      ({i | f i ∈ P} : Finset ι) ∈ powersetCard j (univ : Finset ι) := by
  intro f hf
  rw [mem_powersetCard]
  exact ⟨subset_univ _, (mem_filter.1 hf).2⟩

/-- Functions into `P ∪ Q` with exactly `j` values in `P`. -/
theorem card_filter_count_eq (P Q : Finset α) (hPQ : Disjoint P Q) (j : ℕ) :
    #{f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j} =
      (Fintype.card ι).choose j * (#P ^ j * #Q ^ (Fintype.card ι - j)) := by
  rw [card_eq_sum_card_fiberwise (filter_count_maps P Q j)]
  have hfib : ∀ T ∈ powersetCard j (univ : Finset ι),
      #{f ∈ ({f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}) |
        ({i | f i ∈ P} : Finset ι) = T} = #P ^ j * #Q ^ (Fintype.card ι - j) := by
    intro T hT
    rw [filter_count_fiber P Q hPQ hT, card_piFinset_ite, (mem_powersetCard.1 hT).2]
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- A sum over the functions into `P ∪ Q` with exactly `j` values in `P`, split by the set of
`P`-positions. -/
theorem sum_filter_count {M : Type*} [AddCommMonoid M] (P Q : Finset α) (hPQ : Disjoint P Q)
    (j : ℕ) (F : (ι → α) → M) :
    ∑ f ∈ {f ∈ Fintype.piFinset fun _ : ι => P ∪ Q | #{i | f i ∈ P} = j}, F f =
      ∑ T ∈ powersetCard j (univ : Finset ι),
        ∑ f ∈ Fintype.piFinset fun i => if i ∈ T then P else Q, F f := by
  rw [← sum_fiberwise_of_maps_to (filter_count_maps P Q j) F]
  exact sum_congr rfl fun T hT => by rw [filter_count_fiber P Q hPQ hT]

end Counting

/-- The shell as the functions into `{1, -1} ∪ {0}` with exactly `w` values in `{1, -1}`. -/
theorem shell_eq (d w : ℕ) [NeZero d] : shell d w =
    {f ∈ Fintype.piFinset fun _ : Fin d => ({1, -1} : Finset ℤ) ∪ {0} |
      #{i | f i ∈ ({1, -1} : Finset ℤ)} = w} := by
  ext c
  rw [mem_shell, mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, ?_⟩
    · rcases h1 i with h | h | h <;> simp [h]
    · rw [← h2]
      congr 1
      ext i
      rcases h1 i with h | h | h <;> simp [h]
  · rintro ⟨h1, h2⟩
    have h1' (i : Fin d) : c i = 0 ∨ c i = 1 ∨ c i = -1 := by
      have := h1 i
      simp only [mem_union, mem_insert, mem_singleton] at this
      tauto
    refine ⟨h1', ?_⟩
    rw [← h2]
    congr 1
    ext i
    rcases h1' i with h | h | h <;> simp [h]

/-- The shell has `C(d, w)·2^w` elements. -/
theorem card_shell (d w : ℕ) [NeZero d] : #(shell d w) = d.choose w * 2 ^ w := by
  rw [shell_eq, card_filter_count_eq (ι := Fin d) ({1, -1} : Finset ℤ) {0} (by decide) w]
  simp

/-! ### The filtered pool

A pool is `b` candidate words, uniform and independent. `Acc` is the set of accepted words. The
pool runs out when fewer than `k` candidates are accepted. -/

section Pool

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- The pools of `b` candidates with fewer than `k` accepted ones. -/
def poolFail (Acc : Finset Ω) (b k : ℕ) : Finset (Fin b → Ω) := {ω | #{i | ω i ∈ Acc} < k}

/-- The number of pools of `b` candidates out of `N` words with fewer than `k` in a fixed set of
`m` words: `Σ_{j<k} C(b, j) m^j (N - m)^(b - j)`. -/
def failNum (N m b k : ℕ) : ℕ := ∑ j ∈ range k, b.choose j * (m ^ j * (N - m) ^ (b - j))

theorem card_poolFail_eq (Acc : Finset Ω) (b k : ℕ) :
    #(poolFail Acc b k) = failNum (Fintype.card Ω) #Acc b k := by
  have hmap : ∀ ω ∈ poolFail Acc b k, #{i | ω i ∈ Acc} ∈ range k := fun ω hω =>
    mem_range.2 (mem_filter.1 hω).2
  rw [card_eq_sum_card_fiberwise hmap]
  unfold failNum
  refine sum_congr rfl fun j hj => ?_
  have h := card_filter_count_eq (ι := Fin b) Acc Accᶜ disjoint_compl_right j
  rw [Fintype.card_fin, card_compl] at h
  rw [← h]
  congr 1
  ext ω
  simp only [poolFail, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, union_compl]
  exact ⟨fun h => ⟨fun _ => trivial, h.2⟩, fun h => ⟨h.2 ▸ mem_range.1 hj, h.2⟩⟩

/-- The run-out count is antitone in the accepted set, so a lower bound `m` on the number of
accepted words gives the binomial tail at `m`. -/
theorem card_poolFail_le (Acc : Finset Ω) (b k m : ℕ) (hm : m ≤ #Acc) :
    #(poolFail Acc b k) ≤ failNum (Fintype.card Ω) m b k := by
  obtain ⟨Acc', hsub, hcard⟩ := exists_subset_card_eq hm
  rw [← hcard, ← card_poolFail_eq]
  refine card_le_card fun ω hω => ?_
  simp only [poolFail, mem_filter, mem_univ, true_and] at hω ⊢
  refine lt_of_le_of_lt (card_le_card fun i hi => ?_) hω
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hsub hi

end Pool

/-- The floor `(12/25)·C(128, 31)·2^31` on the number of accepted words. -/
def accFloor : ℕ := 12 * (Nat.choose 128 31 * 2 ^ 31) / 25

theorem accFloor_eq : 25 * accFloor = 12 * (Nat.choose 128 31 * 2 ^ 31) := by decide +kernel

/-- Pool of 172 candidates of 130 bits, 8 masks (L4): run-out at most `2^-79`. The exact value
is `2^-80.13`. -/
theorem failNum_L4 : failNum (2 ^ 130) accFloor 172 8 * 2 ^ 79 ≤ (2 ^ 130) ^ 172 := by
  decide +kernel

/-- Pool of 165 candidates, 7 masks (L5): run-out at most `2^-79`. The exact value is
`2^-79.65`. -/
theorem failNum_L5 : failNum (2 ^ 130) accFloor 165 7 * 2 ^ 79 ≤ (2 ^ 130) ^ 165 := by
  decide +kernel

/-- Pool of 151 candidates, 5 masks (T): run-out at most `2^-79`. The exact value is
`2^-79.09`. -/
theorem failNum_T : failNum (2 ^ 130) accFloor 151 5 * 2 ^ 79 ≤ (2 ^ 130) ^ 151 := by
  decide +kernel

/-! ## 6. The acceptance rate: `α ≥ 12/25` from a dual polynomial

The certificate is a polynomial `Q` of degree 30 in `x = |c(ω)|²` with `Q ≥ 0` on `[0, 31²]` and
`Q ≥ 1` on `[(13 - 351·2^-48)², 31²]`, and the moments `E|c(ω)|^(2k)`, `k ≤ 30`, over the shell
(`certificate.py`; Akita Appendix H.2). Then `Pr[|c(ω)| ≥ 13 - 351·2^-48] ≤ E Q(|c(ω)|²)`, and
the 128 roots come in 64 conjugate pairs with one common law.

Polynomials are lists of natural numbers, lowest degree first; a signed polynomial is a pair
(positive parts, negative parts), so that the kernel only does natural-number arithmetic. -/

section Positivity

/-- The value of a coefficient list. -/
def pev : List ℕ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => a + x * pev p x

/-- The value `Σ g_i t^i u^(n-i)` of a homogeneous form given by its coefficient list. -/
def hev : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | g :: γ, t, u => g * u ^ γ.length + t * hev γ t u

/-- The homogenisation `Σ c_k y^k v^(n-k)` of a coefficient list. -/
def hom : List ℕ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | c :: p, y, v => c * v ^ p.length + y * hom p y v

def mulLinAux (a b : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [b * prev]
  | prev, g :: γ => (b * prev + a * g) :: mulLinAux a b g γ

/-- The coefficients of `(b t + a u) · γ(t, u)`. -/
def mulLin (a b : ℕ) (γ : List ℕ) : List ℕ := mulLinAux a b 0 γ

/-- The coefficients of `c · l + l'` for two forms of the same degree. -/
def addScaled (c : ℕ) : List ℕ → List ℕ → List ℕ
  | x :: l, y :: l' => (c * x + y) :: addScaled c l l'
  | _, _ => []

/-- The coefficients in `t^i u^(n-i)` of `Σ_k p_k (b t + a u)^k (D t + D u)^(n-k)`, and those of
`(D t + D u)^(n+1)`. For `t + u = 1` the first is `D^n · p((a u + b t)/D)`, so its coefficients
are the Bernstein coefficients of `p` on `[a/D, b/D]` up to positive factors. -/
def formPw (a b D : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [1])
  | c :: p =>
    let r := formPw a b D p
    (addScaled c r.2 (mulLin a b r.1), mulLin D D r.2)

/-- Coefficientwise `≤` of two lists of the same length. -/
def leAll : List ℕ → List ℕ → Bool
  | x :: l, y :: l' => decide (x ≤ y) && leAll l l'
  | [], [] => true
  | _, _ => false

/-- The Bernstein coefficients of `pn` on `[a/D, b/D]` are at most those of `pp`. -/
def checkIv (a b D : ℕ) (pp pn : List ℕ) : Bool :=
  leAll (formPw a b D pn).1 (formPw a b D pp).1

/-- Every interval between consecutive breakpoints passes `checkIv`. -/
def checkCover (D : ℕ) (pp pn : List ℕ) : List ℕ → Bool
  | a :: b :: rest => decide (a < b) && checkIv a b D pp pn && checkCover D pp pn (b :: rest)
  | _ => true

theorem length_mulLinAux (a b prev : ℕ) (γ : List ℕ) :
    (mulLinAux a b prev γ).length = γ.length + 1 := by
  induction γ generalizing prev with
  | nil => rfl
  | cons g γ ih => simp [mulLinAux, ih]

theorem hev_mulLinAux (a b prev : ℕ) (γ : List ℕ) (t u : ℝ) :
    hev (mulLinAux a b prev γ) t u = b * prev * u ^ γ.length + (b * t + a * u) * hev γ t u := by
  induction γ generalizing prev with
  | nil => simp [mulLinAux, hev]
  | cons g γ ih =>
    simp only [mulLinAux, hev, ih, length_mulLinAux, List.length_cons]
    push_cast
    ring

theorem hev_mulLin (a b : ℕ) (γ : List ℕ) (t u : ℝ) :
    hev (mulLin a b γ) t u = (b * t + a * u) * hev γ t u := by
  rw [mulLin, hev_mulLinAux]
  simp

theorem length_addScaled (c : ℕ) (l l' : List ℕ) (h : l.length = l'.length) :
    (addScaled c l l').length = l.length := by
  induction l generalizing l' with
  | nil => cases l' <;> simp [addScaled]
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' => simp [addScaled, ih l' (by simpa using h)]

theorem hev_addScaled (c : ℕ) (l l' : List ℕ) (h : l.length = l'.length) (t u : ℝ) :
    hev (addScaled c l l') t u = c * hev l t u + hev l' t u := by
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => simp [addScaled, hev]
    | cons y l' => simp at h
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      have h' : l.length = l'.length := by simpa using h
      simp only [addScaled, hev, ih l' h', length_addScaled c l l' h', h']
      push_cast
      ring

theorem formPw_spec (a b D : ℕ) (p : List ℕ) (t u : ℝ) :
    (formPw a b D p).1.length = p.length ∧ (formPw a b D p).2.length = p.length + 1 ∧
      hev (formPw a b D p).2 t u = (D * t + D * u) ^ p.length ∧
      hev (formPw a b D p).1 t u = hom p (b * t + a * u) (D * t + D * u) := by
  induction p with
  | nil => simp [formPw, hev, hom]
  | cons c p ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hl : (formPw a b D p).2.length = (mulLin a b (formPw a b D p).1).length := by
      rw [mulLin, length_mulLinAux, h1, h2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [formPw]
      rw [length_addScaled _ _ _ hl, h2, List.length_cons]
    · simp only [formPw]
      rw [mulLin, length_mulLinAux, h2, List.length_cons]
    · simp only [formPw]
      rw [hev_mulLin, h3, List.length_cons, pow_succ]
      ring
    · simp only [formPw]
      rw [hev_addScaled _ _ _ hl, hev_mulLin, h3, h4, hom]

theorem hev_le_of_leAll (N P : List ℕ) (h : leAll N P = true) {t u : ℝ} (ht : 0 ≤ t)
    (hu : 0 ≤ u) : N.length = P.length ∧ hev N t u ≤ hev P t u := by
  induction N generalizing P with
  | nil =>
    cases P with
    | nil => simp [hev]
    | cons y P => simp [leAll] at h
  | cons x N ih =>
    cases P with
    | nil => simp [leAll] at h
    | cons y P =>
      simp only [leAll, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hl, hle⟩ := ih P h.2
      have hxy : (x : ℝ) ≤ y := by exact_mod_cast h.1
      refine ⟨by simp [hl], ?_⟩
      simp only [hev, hl]
      have h1 : (x : ℝ) * u ^ P.length ≤ y * u ^ P.length :=
        mul_le_mul_of_nonneg_right hxy (pow_nonneg hu _)
      have h2 : t * hev N t u ≤ t * hev P t u := mul_le_mul_of_nonneg_left hle ht
      linarith

theorem hom_mul (p : List ℕ) (x v : ℝ) : hom p (x * v) v * v = v ^ p.length * pev p x := by
  induction p with
  | nil => simp [hom, pev]
  | cons c p ih =>
    simp only [hom, pev, List.length_cons]
    linear_combination x * v * ih

theorem pev_le_of_checkIv {a b D : ℕ} {pp pn : List ℕ} (hD : 0 < D) (hab : a < b)
    (hlen : pn.length = pp.length) (h : checkIv a b D pp pn = true) {x : ℝ}
    (h1 : (a : ℝ) ≤ D * x) (h2 : (D : ℝ) * x ≤ b) : pev pn x ≤ pev pp x := by
  have hba : (0 : ℝ) < (b : ℝ) - a := by
    have : (a : ℝ) < b := by exact_mod_cast hab
    linarith
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((D : ℝ) * x - a) / (b - a) := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ div_nonneg (by linarith) hba.le
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hba]
    linarith
  have hy : (b : ℝ) * t + a * (1 - t) = D * x := by
    rw [ht]
    field_simp
    ring
  have hle := (hev_le_of_leAll _ _ h ht0 (by linarith : (0 : ℝ) ≤ 1 - t)).2
  rw [(formPw_spec a b D pn t (1 - t)).2.2.2, (formPw_spec a b D pp t (1 - t)).2.2.2, hy,
    show (D : ℝ) * t + D * (1 - t) = D by ring, mul_comm (D : ℝ) x] at hle
  have hn := hom_mul pn x D
  have hp := hom_mul pp x D
  rw [hlen] at hn
  have hmul : (D : ℝ) ^ pp.length * pev pn x ≤ (D : ℝ) ^ pp.length * pev pp x := by
    rw [← hn, ← hp]
    exact mul_le_mul_of_nonneg_right hle hDr.le
  exact le_of_mul_le_mul_left hmul (pow_pos hDr _)

theorem pev_le_of_checkCover_aux {D : ℕ} {pp pn : List ℕ} (hD : 0 < D)
    (hlen : pn.length = pp.length) (a : ℕ) (pts : List ℕ)
    (h : checkCover D pp pn (a :: pts) = true) {x : ℝ} (h1 : (a : ℝ) < D * x)
    (h2 : ∃ c ∈ a :: pts, (D : ℝ) * x ≤ c) : pev pn x ≤ pev pp x := by
  induction pts generalizing a with
  | nil =>
    obtain ⟨c, hc, hx⟩ := h2
    rw [List.mem_singleton] at hc
    subst hc
    exact absurd h1 (not_lt.2 hx)
  | cons b rest ih =>
    simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hxb : (D : ℝ) * x ≤ b
    · exact pev_le_of_checkIv hD h.1.1 hlen h.1.2 h1.le hxb
    · refine ih b h.2 (lt_of_not_ge hxb) ?_
      obtain ⟨c, hc, hx⟩ := h2
      rcases List.mem_cons.1 hc with rfl | hc
      · exact absurd (hx.trans_lt h1) (lt_irrefl _)
      · exact ⟨c, hc, hx⟩

/-- A passing cover proves `pn ≤ pp` on `[a/D, c/D]` for the first breakpoint `a` and every
later breakpoint `c`. -/
theorem pev_le_of_checkCover {D : ℕ} {pp pn : List ℕ} (hD : 0 < D)
    (hlen : pn.length = pp.length) (a b : ℕ) (rest : List ℕ)
    (h : checkCover D pp pn (a :: b :: rest) = true) {x : ℝ} (h1 : (a : ℝ) ≤ D * x)
    (h2 : ∃ c ∈ b :: rest, (D : ℝ) * x ≤ c) : pev pn x ≤ pev pp x := by
  have h' := h
  simp only [checkCover, Bool.and_eq_true, decide_eq_true_eq] at h'
  by_cases hxb : (D : ℝ) * x ≤ b
  · exact pev_le_of_checkIv hD h'.1.1 hlen h'.1.2 h1 hxb
  · exact pev_le_of_checkCover_aux hD hlen b rest h'.2 (lt_of_not_ge hxb) h2

/-- The form of `pev_le_of_checkCover` used on a literal list of breakpoints. -/
theorem pev_le_of_checkCover' {D : ℕ} {pp pn : List ℕ} (hD : 0 < D)
    (hlen : pn.length = pp.length) (pts : List ℕ) (h : checkCover D pp pn pts = true) {x : ℝ}
    (a c : ℕ) (ha : pts.head? = some a) (hc : c ∈ pts.tail) (h1 : (a : ℝ) ≤ D * x)
    (h2 : (D : ℝ) * x ≤ c) : pev pn x ≤ pev pp x := by
  cases pts with
  | nil => simp at ha
  | cons a' t =>
    cases t with
    | nil => simp at hc
    | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at ha
      subst ha
      exact pev_le_of_checkCover hD hlen a' b rest h h1 ⟨c, hc, h2⟩

end Positivity

/-! ### The dual polynomial of the certificate

`(dualPos - dualNeg) / dualDen` is the published degree-30 dual
`Q(x) = Σ_j r_j T_j(2x/961 - 1)` of `refs/cert_d128_w31_gamma13.json` in the power basis.
`cover0` and `cover1` are breakpoints, over the denominators `cover0Den` and `cover1Den`, of
subdivisions of `[0, 961]` and of `[(13 - 351·2^-48)², 961]`. Produced by `filter/gen_alpha.py`;
Lean rechecks every interval. -/

section Dual

/-- Add a constant to a coefficient list. -/
def addConst (m : ℕ) : List ℕ → List ℕ
  | [] => [m]
  | c :: p => (c + m) :: p

theorem pev_addConst (m : ℕ) (p : List ℕ) (x : ℝ) : pev (addConst m p) x = pev p x + m := by
  cases p with
  | nil => simp [addConst, pev]
  | cons c p =>
    simp only [addConst, pev]
    push_cast
    ring

def dualPos : List ℕ :=
  [217414267473139513848928020981172988792565350250073662912863482976280429830786874822981946217994128422565724671340729151200558763910994213014199850333186329759406071611, 338908117060422661377866391432967251621989356609035567096903933761489174290963106083026452564813135371035788549508212752745952519608351698894026581784280432640000000000, 0, 38605533227563576278242883922832621654720040351187165396949038615443090370415102608141432949909726897576820458906594565668945397607253226392613609434943324160000000000, 0, 310831204731413472074622861866321764752135038275320340450826712579575271416891724120076900656917206718002558173523570203111043861421101971515116260373299200000000000, 0, 474870518983381354097747226754166636823278517221723851834749499814065712228650939157632321039629793747035584250301342607158903142349428973642923187896320000000000, 0, 202962873636300708972543637451934526829447784361025282355829189581062484419787865589580402920356785211489915657215281106316196548848797715815695646720000000000, 0, 30052906289738170473599246957153715709809270162159683022393884572906704299281609398197765672987961961892548256556211400973484199915376543478579200000000000, 0, 1765363646761094573047495467992691110442683349309373118940876457072706988296113244076977147339925273873609068029394920370397277510072260362240000000000, 0, 45031985126822293835012540924123485473879996931901667804154784849108850415917608418429637088770337131588427523924660588070851128024104960000000000, 0, 528625070525531647984755984866013331070526828067501754397170291799407904355638752840643974750398970364817785285257989435644717301760000000000, 0, 2944088774960044221619339747586977272846638452694375900546902276637507316388544136667791933488606159795780608443270610529812480000000000, 0, 7803394703096521035402616328622479143089358723786655508327083290549040724704584532566387328857549439323261969520635412480000000000, 0, 9556580218368278778859906687718389292823635768205024745475410958758326698193989086344516742305886676044096649297920000000000, 0, 5000681780776799884039142411165001637614536350779738230168206280020841138474692051934744399136120615343226880000000000, 0, 941245524785177824755244167511639508813640082138859965118057609189384779170580271594785152162468986880000000000, 0, 41203776386109208965702628504727947452886294357701900999709884545021883693459419401647837675520000000000, 0]

def dualNeg : List ℕ :=
  [0, 0, 180342203465334911185091084870323705752180858821956683724634307454199599420310610766837111915144331664848188951604680230279553776418641187801607666853761515520000000000, 0, 4424615664053571026048292290517794964870617036418396174955245866106284931554967872112126231734538532968434465004989714574883014664485497623634134866644172800000000000, 0, 14508038949443102248914877241848907990161367715154007383198139492524528464512087898642571567177475772970558628675464938262145014808272772351390840552161280000000000, 0, 11331111477931422716068468444970127494780103759217324391941879106533002713074858326669567747383312187850761128466176875225094202244342905165765138186240000000000, 0, 2792271080039599702816972803055451182426513013262179876711812228640683462474156617635540939757559412402885356374361037172023791874572760522235576320000000000, 0, 256877594475038320777715853967973077312927097922558347957735985606000435509509565109324561830614431717567827892015806696823840748841988333240320000000000, 0, 9853510992949453236714316730041997884397019485230109187816036602667984207770534651853812963392340602040285948547231006314008008131755376640000000000, 0, 169578015369495902569483642732162204316730484356050922483416047683372635922763631789171437881886376349048219391723594959582523083980800000000000, 0, 1368206102738231382548245011880326781527974506105055676625226166784420453230617707825175755807450242054851083567728114421622374400000000000, 0, 5264373191970394244333211783765466523890117210188679666815893094505098330058796679350619484605885961694828733494911723110400000000000, 0, 9543392758847213733151638273286876795332573204264072223700496160606746018410746727139835672787490522884000325870551040000000000, 0, 7747281478667693318399492902111743247745060416896438523385974290043403486293375603308236668562932652179749601280000000000, 0, 2507852597797524040761214500014289954399674745863123777571396891693949607858862780934243137157279388794880000000000, 0, 248628510189757335249557571022828637962096130381562633759818088812732706246123328857965862689177600000000000, 0, 3221606231955471826272900852413274609112904065154690347569570881466989906627157165667778560000000000]

def dualDen : ℕ := 708744733874176823325584856815109134343770558204257295548482262786464456532715657163502532224376690925816854619861291552463884285312162381626991488684665455247360000000000

def cover0Den : ℕ := 256

def cover0 : List ℕ :=
  [0, 7688, 15376, 23064, 30752, 61504, 92256, 107632, 123008, 138384, 142228, 146072, 153760, 169136, 172980, 176824, 184512, 192200, 196044, 199888, 215264, 219108, 222952, 230640, 232562, 234484, 238328, 242172, 243133, 244094, 246016]

def cover1Den : ℕ := 324518553658426726783156020576256

def cover1 : List ℕ :=
  [54843635568263595264702325896515584, 70907303974356375838071739013844736, 72915262525117973409742915653510880, 74923221075879570981414092293177024, 78939138177402766124756445572509312, 86970972380449156411441152131173888, 95002806583495546698125858689838464, 97010765134257144269797035329504608, 98014744409637943055632623649337680, 99018723685018741841468211969170752, 103034640786541936984810565248503040, 119098309192634717558179978365832192, 123114226294157912701522331645164480, 125122184844919510273193508284830624, 125624174482609909666111302444747160, 125875169301455109362570199524705428, 126126164120300309059029096604663696, 127130143395681107844864684924496768, 135161977598727498131549391483161344, 151225646004820278704918804600490496, 167289314410913059278288217717819648, 175321148613959449564972924276484224, 176325127889340248350808512596317296, 176827117527030647743726306756233832, 176952614936453247591955755296212966, 177078112345875847440185203836192100, 177329107164721047136644100916150368, 179337065715482644708315277555816512, 183352982817005839851657630835148800, 215480319629191400998396457069807104, 219496236730714596141738810349139392, 219998226368404995534656604509055928, 220249221187250195231115501589014196, 220311969891961495155230225859003763, 220374718596672795079344950128993330, 220500216006095394927574398668972464, 221504195281476193713409986988805536, 223512153832237791285081163628471680, 231543988035284181571765870187136256, 247607656441376962145135283304465408, 251623573542900157288477636583797696, 252125563180590556681395430743714232, 252376557999435756377854327823672500, 252502055408858356226083776363651634, 252564804113569656150198500633641201, 252627552818280956074313224903630768, 253631532093661754860148813223463840, 255639490644423352431819989863129984, 263671324847469742718504696421794560, 271703159050516133005189402980459136, 275719076152039328148531756259791424, 277727034702800925720202932899457568, 277978029521646125416661829979415836, 278040778226357425340776554249405403, 278103526931068725264891278519394970, 278229024340491325113120727059374104, 278731013978181724506038521219290640, 279734993253562523291874109539123712, 295798661659655303865243522656452864, 296300651297345703258161316816369400, 296551646116190902954620213896327668, 296614394820902202878734938166317235, 296677143525613502802849662436306802, 296802640935036102651079110976285936, 297806620210416901436914699296119008, 299814578761178499008585875935785152, 303830495862701694151928229215117440, 307846412964224889295270582494449728, 307971910373647489143500031034428862, 308034659078358789067614755304418429, 308097407783070088991729479574407996, 308348402601915288688188376654366264, 308850392239605688081106170814282800, 309854371514986486866941759134115872, 311862330065748084438612935773782016]

def tailNum : ℕ := 13389559464908104312671466283329

def cover1Lo : ℕ := 54843635568263595264702325896515584

theorem cover0_ok : checkCover cover0Den dualPos dualNeg cover0 = true := by decide +kernel

theorem cover1_ok : checkCover cover1Den dualPos (addConst dualDen dualNeg) cover1 = true := by
  decide +kernel

end Dual

/-! ### From the dual polynomial to the size of the inner set -/

section Tail

variable {d : ℕ} [NeZero d]

/-- `ω^v · (act u v c)(ω^u) = c(ω)`: the explicit form of `eval_act`. -/
theorem eval_act_pow (u v : ℕ) (hu : Nat.Coprime u d) (c : Fin d → ℤ) {ω : ℂ}
    (hω : ω ^ d = -1) : ω ^ v * eval (act u v c) (ω ^ u) = eval c ω := by
  unfold eval
  rw [mul_sum]
  have hterm (i : Fin d) : ω ^ v * ((act u v c i : ℂ) * (ω ^ u) ^ (i : ℕ)) =
      (c (perm u v i) : ℂ) * ω ^ ((perm u v i : Fin d) : ℕ) := by
    have h := nega_mul_pow c hω (u * i + v)
    have hpow : ω ^ (u * i + v) = (ω ^ u) ^ (i : ℕ) * ω ^ v := by rw [pow_add, pow_mul]
    rw [hpow] at h
    refine Eq.trans ?_ h
    unfold act
    ring
  simp_rw [hterm]
  exact (perm_bijective u v hu).sum_comp fun j => (c j : ℂ) * ω ^ (j : ℕ)

theorem shell_invariant (w : ℕ) : Invariant (shell d w) := fun u v hu _ hc =>
  mem_shell.2 ((mem_shell.1 hc).act u v hu.coprime_mul_left_right)

/-- All roots `ω^u`, `u` odd, see the same law of `|c(·)|` over the shell. -/
theorem sum_shell_eval_pow {M : Type*} [AddCommMonoid M] (w u : ℕ) (hu : Nat.Coprime u (2 * d))
    {ω : ℂ} (hω : ω ^ d = -1) (F : ℝ → M) :
    ∑ c ∈ shell d w, F ‖eval c (ω ^ u)‖ = ∑ c ∈ shell d w, F ‖eval c ω‖ := by
  rw [← (shell_invariant w).sum_comp u 0 hu fun c => F ‖eval c (ω ^ u)‖]
  refine sum_congr rfl fun c _ => ?_
  have h := eval_act_pow u 0 hu.coprime_mul_left_right c hω
  rw [pow_zero, one_mul] at h
  rw [h]

omit [NeZero d] in
theorem oddRoot_eq_pow (k : ℕ) : oddRoot d k = oddRoot d 0 ^ (2 * k + 1) := by
  unfold oddRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem coprime_odd_two_pow (e n : ℕ) : Nat.Coprime (2 * n + 1) (2 * 2 ^ e) := by
  rw [← pow_succ']
  exact Nat.Coprime.pow_right _ (Nat.coprime_two_right.2 ⟨n, rfl⟩)

theorem norm_eval_le {w : ℕ} {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1) :
    ‖eval c ω‖ ≤ w := by
  unfold eval
  refine (norm_sum_le _ _).trans ?_
  rw [← hc.2, card_filter]
  push_cast
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_pow, norm_eq_one_of_pow_eq_neg_one hω, one_pow, mul_one]
  rcases hc.1 i with h | h | h <;> simp [h]

omit [NeZero d] in
theorem eval_conj (c : Fin d → ℤ) (ω : ℂ) :
    eval c ((starRingEnd ℂ) ω) = (starRingEnd ℂ) (eval c ω) := by
  unfold eval
  rw [map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, map_intCast]

omit [NeZero d] in
theorem conj_ne_self (hd : Even d) {ω : ℂ} (hω : ω ^ d = -1) : (starRingEnd ℂ) ω ≠ ω := by
  intro h
  obtain ⟨r, rfl⟩ := Complex.conj_eq_iff_real.1 h
  have h1 : (r : ℝ) ^ d = -1 := by exact_mod_cast hω
  have h2 : 0 ≤ r ^ d := hd.pow_nonneg r
  linarith

/-- The moment `Σ_c |c(ζ)|^(2k)` over the shell, `ζ = exp(iπ/d)`. -/
noncomputable def momentSum (d w k : ℕ) [NeZero d] : ℝ :=
  ∑ c ∈ shell d w, (‖eval c (oddRoot d 0)‖ ^ 2) ^ k

/-- The inner product of two coefficient lists. -/
def dotN : List ℕ → List ℕ → ℕ
  | a :: p, b :: M => a * b + dotN p M
  | _, _ => 0

omit [NeZero d] in
theorem sum_pow_mul_pev {ι : Type*} (s : Finset ι) (y : ι → ℝ) (p M : List ℕ) (m : ℕ)
    (hlen : p.length ≤ M.length)
    (hM : ∀ j (hj : j < M.length), ∑ c ∈ s, y c ^ (m + j) = M[j]) :
    ∑ c ∈ s, y c ^ m * pev p (y c) = dotN p M := by
  induction p generalizing M m with
  | nil => simp [pev, dotN]
  | cons a p ih =>
    cases M with
    | nil => simp at hlen
    | cons b M =>
      have h0 := hM 0 (by simp)
      have hrest := ih M (m + 1) (by simpa using hlen) fun j hj => by
        have := hM (j + 1) (by simpa using hj)
        rw [show m + 1 + j = m + (j + 1) by ring]
        simpa using this
      simp only [List.getElem_cons_zero, add_zero] at h0
      simp only [pev, dotN]
      push_cast
      rw [← hrest, ← h0, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      ring

/-- **The dual bound.** If `pp - pn ≥ 0` on `[0, w²]` and `pp - pn ≥ m` on `[t², w²]`, then
`2m` times the number of shell elements outside the inner set `{ρ < t}` is at most `d` times
the sum of `(pp - pn)(|c(ζ)|²)` over the shell. The factor is `d/2`, not `d`: the roots come in
conjugate pairs, and all of them see the same law. -/
theorem card_sdiff_inner_le {e : ℕ} (hd : d = 2 ^ e) (he : e ≠ 0) (w : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (pp pn : List ℕ) (m : ℕ)
    (h0 : ∀ x : ℝ, 0 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x ≤ pev pp x)
    (h1 : ∀ x : ℝ, t ^ 2 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x + m ≤ pev pp x) :
    (2 * m * #(shell d w \ inner d w t) : ℝ) ≤
      d * ∑ c ∈ shell d w, (pev pp (‖eval c (oddRoot d 0)‖ ^ 2) -
        pev pn (‖eval c (oddRoot d 0)‖ ^ 2)) := by
  have hev : Even d := by
    rw [hd]
    exact (Nat.even_pow' he).2 even_two
  set g : ℝ → ℝ := fun y => pev pp (y ^ 2) - pev pn (y ^ 2) with hg
  have hsq {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1) :
      ‖eval c ω‖ ^ 2 ≤ (w : ℝ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_eval_le hc hω) 2
  have hnn {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1) :
      0 ≤ g ‖eval c ω‖ := by
    have := h0 _ (sq_nonneg ‖eval c ω‖) (hsq hc hω)
    simp only [hg]
    linarith
  have hbig {c : Fin d → ℤ} (hc : IsShell w c) {ω : ℂ} (hω : ω ^ d = -1)
      (hlarge : t ≤ ‖eval c ω‖) : (m : ℝ) ≤ g ‖eval c ω‖ := by
    have := h1 _ (pow_le_pow_left₀ ht hlarge 2) (hsq hc hω)
    simp only [hg]
    linarith
  have hA : ∀ c ∈ shell d w \ inner d w t,
      (2 * m : ℝ) ≤ ∑ k : Fin d, g ‖eval c (oddRoot d k)‖ := by
    intro c hc
    rw [mem_sdiff, mem_shell, inner, mem_level] at hc
    obtain ⟨hcs, hcn⟩ := hc
    have hns : ¬ Spectral (· < t) c := fun h => hcn ⟨hcs, h⟩
    unfold Spectral at hns
    push Not at hns
    obtain ⟨ω, hω, hlarge⟩ := hns
    have hω' : (starRingEnd ℂ) ω ^ d = -1 := by
      rw [← map_pow, hω]
      simp
    obtain ⟨k1, hk1, hr1⟩ := exists_oddRoot hω
    obtain ⟨k2, hk2, hr2⟩ := exists_oddRoot hω'
    have hne : (⟨k1, hk1⟩ : Fin d) ≠ ⟨k2, hk2⟩ := by
      intro h
      have hk : k1 = k2 := congrArg Fin.val h
      rw [hk, hr2] at hr1
      exact conj_ne_self hev hω hr1
    have hsub : ({⟨k1, hk1⟩, ⟨k2, hk2⟩} : Finset (Fin d)) ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun k : Fin d => g ‖eval c (oddRoot d k)‖)
      hsub fun k _ _ => hnn hcs (oddRoot_pow k)
    rw [sum_pair hne] at hle
    have b1 : (m : ℝ) ≤ g ‖eval c (oddRoot d k1)‖ := by
      rw [hr1]
      exact hbig hcs hω hlarge
    have b2 : (m : ℝ) ≤ g ‖eval c (oddRoot d k2)‖ := by
      rw [hr2, eval_conj, Complex.norm_conj]
      exact hbig hcs hω hlarge
    simp only at hle
    linarith
  have hfreq (k : Fin d) : ∑ c ∈ shell d w, g ‖eval c (oddRoot d k)‖ =
      ∑ c ∈ shell d w, g ‖eval c (oddRoot d 0)‖ := by
    rw [oddRoot_eq_pow]
    refine sum_shell_eval_pow w (2 * k + 1) ?_ (oddRoot_pow 0) g
    have hk := coprime_odd_two_pow e (k : ℕ)
    rwa [← hd] at hk
  calc (2 * m * #(shell d w \ inner d w t) : ℝ)
      = ∑ _c ∈ shell d w \ inner d w t, (2 * m : ℝ) := by
        rw [sum_const, nsmul_eq_mul]
        ring
    _ ≤ ∑ c ∈ shell d w \ inner d w t, ∑ k : Fin d, g ‖eval c (oddRoot d k)‖ := sum_le_sum hA
    _ ≤ ∑ c ∈ shell d w, ∑ k : Fin d, g ‖eval c (oddRoot d k)‖ :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun c hc _ =>
          sum_nonneg fun k _ => hnn (mem_shell.1 hc) (oddRoot_pow k)
    _ = ∑ k : Fin d, ∑ c ∈ shell d w, g ‖eval c (oddRoot d k)‖ := sum_comm
    _ = d * ∑ c ∈ shell d w, g ‖eval c (oddRoot d 0)‖ := by
        rw [sum_congr rfl fun k _ => hfreq k]
        simp

theorem inner_subset_shell (w : ℕ) (t : ℝ) : inner d w t ⊆ shell d w := fun _ hc =>
  mem_shell.2 (mem_level.1 hc).1

/-- The size of the inner set from the dual polynomial and the moment list `M`. -/
theorem card_inner_ge {e : ℕ} (hd : d = 2 ^ e) (he : e ≠ 0) (w : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (pp pn M : List ℕ) (m : ℕ) (hlp : pp.length ≤ M.length) (hln : pn.length ≤ M.length)
    (h0 : ∀ x : ℝ, 0 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x ≤ pev pp x)
    (h1 : ∀ x : ℝ, t ^ 2 ≤ x → x ≤ (w : ℝ) ^ 2 → pev pn x + m ≤ pev pp x)
    (hM : ∀ j (hj : j < M.length), momentSum d w j = M[j]) :
    2 * m * #(shell d w \ inner d w t) + d * dotN pn M ≤ d * dotN pp M ∧
      #(shell d w \ inner d w t) + #(inner d w t) = #(shell d w) := by
  have h := card_sdiff_inner_le hd he w ht pp pn m h0 h1
  have hdot (p : List ℕ) (hl : p.length ≤ M.length) :
      ∑ c ∈ shell d w, pev p (‖eval c (oddRoot d 0)‖ ^ 2) = dotN p M := by
    have := sum_pow_mul_pev (shell d w) (fun c => ‖eval c (oddRoot d 0)‖ ^ 2) p M 0 hl
      fun j hj => by
        rw [zero_add]
        exact hM j hj
    simpa using this
  rw [sum_sub_distrib, hdot pp hlp, hdot pn hln] at h
  refine ⟨?_, ?_⟩
  · have h' : (2 * m * #(shell d w \ inner d w t) + d * dotN pn M : ℝ) ≤ d * dotN pp M := by
      linarith
    exact_mod_cast h'
  · rw [card_sdiff_of_subset (inner_subset_shell w t)]
    have := card_le_card (inner_subset_shell (d := d) w t)
    omega

end Tail

/-! ### The moments of `|c(ζ)|²` over the shell

`Σ_c |c(ζ)|^(2k)` is computed through exponential generating functions: the sum of
`exp(X·Σ_i c_i y_i)` over the signed `s`-subsets is the elementary symmetric function `e_s` of
the series `exp(y_i X) + exp(-y_i X)`, Newton's identities give `e_s` from the power sums, and
the power sums of `y_i = 2cos(πi/d)` are binomial coefficients (`annulus.md`, "Low frequencies
by exact moments"; `moments.py`). -/

section Egf

/-- `exp(a X)` as a formal power series. -/
noncomputable def expS (a : ℝ) : PowerSeries ℝ := PowerSeries.rescale a (PowerSeries.exp ℝ)

theorem coeff_expS (a : ℝ) (n : ℕ) : PowerSeries.coeff n (expS a) = a ^ n / n.factorial := by
  unfold expS
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp [div_eq_mul_inv]

theorem expS_zero : expS 0 = 1 := by
  unfold expS
  rw [PowerSeries.rescale_zero_apply]
  simp

theorem expS_mul (a b : ℝ) : expS a * expS b = expS (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

theorem prod_expS {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ∏ i ∈ s, expS (a i) = expS (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expS_zero]
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, ih, expS_mul]

theorem expS_pow (a : ℝ) (n : ℕ) : expS a ^ n = expS (n * a) := by
  induction n with
  | zero => simp [expS_zero]
  | succ n ih =>
    rw [pow_succ, ih, expS_mul]
    congr 1
    push_cast
    ring

variable {d : ℕ} [NeZero d]

/-- The series `exp(y_i X) + exp(-y_i X)`. -/
noncomputable def coshS (y : Fin d → ℝ) (i : Fin d) : PowerSeries ℝ := expS (y i) + expS (-y i)

/-- The elementary symmetric function `e_s` of the series `coshS y i`. -/
noncomputable def esS (y : Fin d → ℝ) (s : ℕ) : PowerSeries ℝ :=
  ∑ T ∈ powersetCard s (univ : Finset (Fin d)), ∏ i ∈ T, coshS y i

/-- The power sum `p_j` of the series `coshS y i`. -/
noncomputable def psS (y : Fin d → ℝ) (j : ℕ) : PowerSeries ℝ := ∑ i, coshS y i ^ j

/-- The generating function of the linear form `Σ_i c_i y_i` over the signed `s`-subsets is
`e_s`. -/
theorem sum_shell_expS (y : Fin d → ℝ) (s : ℕ) :
    ∑ c ∈ shell d s, expS (∑ i, (c i : ℝ) * y i) = esS y s := by
  rw [shell_eq, sum_filter_count _ _ (by decide)]
  unfold esS
  refine sum_congr rfl fun T _ => ?_
  simp_rw [← prod_expS]
  rw [← prod_univ_sum (fun i : Fin d => if i ∈ T then ({1, -1} : Finset ℤ) else {0})
    fun i (x : ℤ) => expS ((x : ℝ) * y i)]
  have h (i : Fin d) : ∑ x ∈ (if i ∈ T then ({1, -1} : Finset ℤ) else {0}),
      expS ((x : ℝ) * y i) = if i ∈ T then coshS y i else 1 := by
    split_ifs
    · rw [sum_pair (by decide)]
      simp [coshS]
    · simp [expS_zero]
  simp_rw [h]
  rw [prod_ite_mem, univ_inter]

/-- `n!` times the `n`-th coefficient of `e_s` is the `n`-th moment sum of the linear form. -/
theorem sum_shell_pow (y : Fin d → ℝ) (s n : ℕ) :
    ∑ c ∈ shell d s, (∑ i, (c i : ℝ) * y i) ^ n =
      n.factorial * PowerSeries.coeff n (esS y s) := by
  rw [← sum_shell_expS, map_sum, mul_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [coeff_expS]
  have : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  field_simp

end Egf

section Newton

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
/-- Newton's identity for the series `coshS y i`. -/
theorem newton_esS (y : Fin d → ℝ) (s : ℕ) :
    (s : PowerSeries ℝ) * esS y s = (-1) ^ (s + 1) *
      ∑ a ∈ antidiagonal s with a.1 < s, (-1) ^ a.1 * esS y a.1 * psS y a.2 := by
  have h := congrArg (MvPolynomial.aeval (R := ℤ) (coshS y))
    (MvPolynomial.mul_esymm_eq_sum (Fin d) ℤ s)
  simpa [MvPolynomial.esymm, MvPolynomial.psum, esS, psS, map_sum, map_prod] using h

/-- The sign moments `Σ_m C(j, m) (2m - j)^n` of `moments.py`. -/
noncomputable def sigmaR (j n : ℕ) : ℝ :=
  ∑ m ∈ range (j + 1), (j.choose m : ℝ) * ((2 * m : ℝ) - j) ^ n

omit [NeZero d] in
theorem coeff_coshS_pow (y : Fin d → ℝ) (i : Fin d) (j n : ℕ) :
    PowerSeries.coeff n (coshS y i ^ j) = sigmaR j n * y i ^ n / n.factorial := by
  unfold coshS sigmaR
  rw [add_pow, map_sum, sum_mul, sum_div]
  refine sum_congr rfl fun m hm => ?_
  have hmj : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
  rw [expS_pow, expS_pow, expS_mul, mul_comm, ← nsmul_eq_mul, map_nsmul, coeff_expS,
    nsmul_eq_mul, Nat.cast_sub hmj,
    show (m : ℝ) * y i + ((j : ℝ) - m) * -y i = ((2 * m : ℝ) - j) * y i by ring, mul_pow]
  ring

omit [NeZero d] in
theorem coeff_psS (y : Fin d → ℝ) (j n : ℕ) :
    PowerSeries.coeff n (psS y j) = sigmaR j n * (∑ i, y i ^ n) / n.factorial := by
  unfold psS
  rw [map_sum, mul_sum, sum_div]
  exact sum_congr rfl fun i _ => coeff_coshS_pow y i j n

theorem sigmaR_odd (j : ℕ) {n : ℕ} (hn : Odd n) : sigmaR j n = 0 := by
  unfold sigmaR
  have h := sum_range_reflect (fun m => (j.choose m : ℝ) * ((2 * m : ℝ) - j) ^ n) (j + 1)
  have hneg : ∀ m ∈ range (j + 1), (j.choose (j + 1 - 1 - m) : ℝ) *
      ((2 * ((j + 1 - 1 - m : ℕ) : ℝ)) - j) ^ n = -((j.choose m : ℝ) * ((2 * m : ℝ) - j) ^ n) := by
    intro m hm
    have hmj : m ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hm)
    rw [Nat.add_sub_cancel, Nat.choose_symm hmj, Nat.cast_sub hmj,
      show (2 * ((j : ℝ) - m) - j) = -((2 * m : ℝ) - j) by ring, hn.neg_pow]
    ring
  rw [sum_congr rfl hneg, sum_neg_distrib] at h
  linarith

end Newton

section Roots

variable {d : ℕ} [NeZero d]

theorem zeta_primitive : IsPrimitiveRoot (oddRoot d 0) (2 * d) := by
  have hd : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have h := Complex.isPrimitiveRoot_exp (2 * d) (by have := NeZero.ne d; omega)
  have he : oddRoot d 0 = Complex.exp (2 * Real.pi * Complex.I / ((2 * d : ℕ) : ℂ)) := by
    unfold oddRoot
    congr 1
    push_cast
    field_simp
    ring
  rw [he]
  exact h

theorem zeta_mul_conj : oddRoot d 0 * (starRingEnd ℂ) (oddRoot d 0) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eq_one_of_pow_eq_neg_one (oddRoot_pow 0)]
  simp

theorem zeta_pow_mul_conj_ne_one {a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d) (hab : a ≠ b) :
    oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b ≠ 1 := by
  intro h
  have h2 : oddRoot d 0 ^ a = oddRoot d 0 ^ b := by
    have h3 : oddRoot d 0 ^ a * ((starRingEnd ℂ) (oddRoot d 0) ^ b * oddRoot d 0 ^ b) =
        oddRoot d 0 ^ b := by rw [← mul_assoc, h, one_mul]
    rwa [← mul_pow, mul_comm ((starRingEnd ℂ) (oddRoot d 0)), zeta_mul_conj, one_pow,
      mul_one] at h3
  exact hab (zeta_primitive.pow_inj ha hb h2)

theorem sum_zeta_pow {a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d) (hev : Even (a + b)) :
    ∑ i : Fin d, (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) ^ (i : ℕ) =
      if a = b then (d : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) ^ i) d]
  split_ifs with h
  · subst h
    rw [← mul_pow, zeta_mul_conj]
    simp
  · rw [geom_sum_eq (zeta_pow_mul_conj_ne_one ha hb h)]
    have hconj : (starRingEnd ℂ) (oddRoot d 0) ^ d = -1 := by
      rw [← map_pow, oddRoot_pow]
      simp
    have hone : (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) ^ d = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul, oddRoot_pow,
        hconj, ← pow_add, hev.neg_one_pow]
    rw [hone]
    simp

/-- `y_i = 2cos(πi/d)`, twice the real part of `ζ^i`. -/
noncomputable def yv (d : ℕ) (i : Fin d) : ℝ := 2 * (oddRoot d 0 ^ (i : ℕ)).re

omit [NeZero d] in
theorem yv_cast (i : Fin d) : ((yv d i : ℝ) : ℂ) =
    oddRoot d 0 ^ (i : ℕ) + (starRingEnd ℂ) (oddRoot d 0) ^ (i : ℕ) := by
  unfold yv
  rw [← map_pow, Complex.add_conj]

/-- The power sums of the `y_i`: `Σ_i y_i^(2l) = d·C(2l, l)` for `l < d`. -/
theorem sum_yv_pow {l : ℕ} (hl : l < d) :
    ∑ i, yv d i ^ (2 * l) = d * ((2 * l).choose l : ℝ) := by
  have hc : ((∑ i, yv d i ^ (2 * l) : ℝ) : ℂ) = ((d * ((2 * l).choose l : ℝ) : ℝ) : ℂ) := by
    push_cast
    simp_rw [yv_cast, add_pow]
    rw [sum_comm]
    have hterm : ∀ m ∈ range (2 * l + 1), ∑ i : Fin d, (oddRoot d 0 ^ (i : ℕ)) ^ m *
        ((starRingEnd ℂ) (oddRoot d 0) ^ (i : ℕ)) ^ (2 * l - m) * ((2 * l).choose m : ℂ) =
        if m = l then (d : ℂ) * ((2 * l).choose l : ℂ) else 0 := by
      intro m hm
      have hm' : m ≤ 2 * l := Nat.lt_succ_iff.1 (mem_range.1 hm)
      rw [← sum_mul]
      have hpw (i : Fin d) : (oddRoot d 0 ^ (i : ℕ)) ^ m *
          ((starRingEnd ℂ) (oddRoot d 0) ^ (i : ℕ)) ^ (2 * l - m) =
          (oddRoot d 0 ^ m * (starRingEnd ℂ) (oddRoot d 0) ^ (2 * l - m)) ^ (i : ℕ) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (i : ℕ) m,
          mul_comm (i : ℕ) (2 * l - m)]
      simp_rw [hpw]
      rw [sum_zeta_pow (by omega) (by omega) ⟨l, by omega⟩]
      by_cases h : m = l
      · subst h
        simp [show 2 * m - m = m by omega]
      · have h' : m ≠ 2 * l - m := by omega
        simp [h, h']
    have hmem : l ∈ range (2 * l + 1) := mem_range.2 (by omega)
    rw [sum_congr rfl hterm, sum_ite_eq' (range (2 * l + 1)) l]
    simp only [hmem, ↓reduceIte]
  exact_mod_cast hc

/-- Rotation by `ζ` kills the mixed moments `Σ_c c(ζ)^a conj(c(ζ))^b`, `a ≠ b`. -/
theorem sum_shell_eval_pow_conj (w : ℕ) {a b : ℕ} (ha : a < 2 * d) (hb : b < 2 * d)
    (hab : a ≠ b) :
    ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a * (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b =
      0 := by
  have hinv := (shell_invariant w).sum_comp 1 1 (Nat.coprime_one_left _) fun c : Fin d → ℤ =>
    eval c (oddRoot d 0) ^ a * (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b
  have hc (c : Fin d → ℤ) : eval c (oddRoot d 0) ^ a * (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b =
      (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) *
        (eval (act 1 1 c) (oddRoot d 0) ^ a *
          (starRingEnd ℂ) (eval (act 1 1 c) (oddRoot d 0)) ^ b) := by
    have h := eval_act_pow 1 1 (Nat.coprime_one_left d) c (oddRoot_pow (d := d) 0)
    rw [pow_one] at h
    rw [← h, map_mul]
    ring
  have hS : ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a *
      (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b =
      (oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) *
        ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a *
          (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b := by
    conv_lhs => rw [sum_congr rfl fun c _ => hc c, ← mul_sum, hinv]
  have hne := zeta_pow_mul_conj_ne_one ha hb hab
  have hzero : (1 - oddRoot d 0 ^ a * (starRingEnd ℂ) (oddRoot d 0) ^ b) *
      ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ a *
        (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ b = 0 := by
    linear_combination hS
  rcases mul_eq_zero.1 hzero with h | h
  · exact absurd (sub_eq_zero.1 h).symm hne
  · exact h

/-- The even moments of the real projection `Σ_i c_i y_i = 2 Re c(ζ)` are the moments of
`|c(ζ)|²` times a central binomial coefficient, for `k < d`. -/
theorem sum_shell_proj_pow (w : ℕ) {k : ℕ} (hk : k < d) :
    ∑ c ∈ shell d w, (∑ i, (c i : ℝ) * yv d i) ^ (2 * k) =
      ((2 * k).choose k : ℝ) * momentSum d w k := by
  have hproj (c : Fin d → ℤ) : ∑ i, ((c i : ℤ) : ℂ) * ((yv d i : ℝ) : ℂ) =
      eval c (oddRoot d 0) + (starRingEnd ℂ) (eval c (oddRoot d 0)) := by
    unfold eval
    rw [map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [yv_cast, map_mul, map_pow, map_intCast]
    ring
  have hcc : ((∑ c ∈ shell d w, (∑ i, (c i : ℝ) * yv d i) ^ (2 * k) : ℝ) : ℂ) =
      ((((2 * k).choose k : ℝ) * momentSum d w k : ℝ) : ℂ) := by
    unfold momentSum
    push_cast
    simp_rw [hproj, add_pow]
    rw [sum_comm]
    have hterm : ∀ m ∈ range (2 * k + 1), ∑ c ∈ shell d w, eval c (oddRoot d 0) ^ m *
        (starRingEnd ℂ) (eval c (oddRoot d 0)) ^ (2 * k - m) * ((2 * k).choose m : ℂ) =
        if m = k then ((2 * k).choose k : ℂ) *
          ∑ c ∈ shell d w, ((‖eval c (oddRoot d 0)‖ : ℂ) ^ 2) ^ k else 0 := by
      intro m hm
      have hm' : m ≤ 2 * k := Nat.lt_succ_iff.1 (mem_range.1 hm)
      rw [← sum_mul]
      by_cases h : m = k
      · subst h
        simp only [↓reduceIte]
        rw [mul_comm]
        congr 1
        refine sum_congr rfl fun c _ => ?_
        rw [show 2 * m - m = m by omega, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        push_cast
        rfl
      · simp only [h, ↓reduceIte]
        rw [sum_shell_eval_pow_conj w (by omega) (by omega) (by omega), zero_mul]
    have hmem : k ∈ range (2 * k + 1) := mem_range.2 (by omega)
    rw [sum_congr rfl hterm, sum_ite_eq' (range (2 * k + 1)) k]
    simp only [hmem, ↓reduceIte]
  exact_mod_cast hcc

end Roots

/-! ### The moment table

`esTable[s][k] = 60!·[X^(2k)] e_s` and `psTable[j][l] = 60!·[X^(2l)] p_j` for `d = 128`,
`s, j ≤ 31`, `k, l ≤ 30`, and `moments[k] = Σ_c |c(ζ)|^(2k)` over the signed 31-subsets.
Produced by `filter/gen_alpha.py`. Lean checks the power-sum table against its closed form, the
table of `e_s` against Newton's identity, and the moments against row 31. -/

section Table

def sumTo : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumTo n f + f n

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ l ∈ range n, f l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

def allTo : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, p => allTo n p && p n

theorem allTo_iff (n : ℕ) (p : ℕ → Bool) : allTo n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allTo]
  | succ n ih =>
    rw [allTo, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact h1 i h
      · exact h2
    · exact fun h => ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)⟩

/-- The coefficient `k` of the product of two coefficient lists. -/
def cdot (u v : List ℕ) (k : ℕ) : ℕ := sumTo (k + 1) fun l => u.getD l 0 * v.getD (k - l) 0

/-- The terms of Newton's identity for row `s` with sign `+`. -/
def rowPos (A B : List (List ℕ)) (s k : ℕ) : ℕ :=
  sumTo s fun i => if (s + 1 + i) % 2 = 0 then cdot (A.getD i []) (B.getD (s - i) []) k else 0

/-- The terms of Newton's identity for row `s` with sign `-`. -/
def rowNeg (A B : List (List ℕ)) (s k : ℕ) : ℕ :=
  sumTo s fun i => if (s + 1 + i) % 2 = 1 then cdot (A.getD i []) (B.getD (s - i) []) k else 0

/-- Newton's identity `s·F·A_s = Σ_{i<s} (-1)^(s+1+i) A_i · B_(s-i)` on the coefficients
`k ≤ K`, rows `s ≤ w`. -/
def checkTable (A B : List (List ℕ)) (F w K : ℕ) : Bool :=
  allTo (w + 1) fun s => allTo (K + 1) fun k =>
    decide (s * F * (A.getD s []).getD k 0 + rowNeg A B s k = rowPos A B s k)

/-- The sign moment `Σ_m C(j, m) |2m - j|^n`. -/
def sigmaN (j n : ℕ) : ℕ := sumTo (j + 1) fun m => j.choose m * (2 * m - j + (j - 2 * m)) ^ n

/-- `B[j][l]·(2l)! = σ(j, 2l)·d·C(2l, l)·F`. -/
def checkB (B : List (List ℕ)) (d F w K : ℕ) : Bool :=
  allTo (w + 1) fun j => allTo (K + 1) fun l =>
    decide ((B.getD j []).getD l 0 * (2 * l).factorial =
      sigmaN j (2 * l) * (d * (2 * l).choose l) * F)

/-- Row 0 is the series `F`. -/
def checkRow0 (A : List (List ℕ)) (F K : ℕ) : Bool :=
  allTo (K + 1) fun k => decide ((A.getD 0 []).getD k 0 = if k = 0 then F else 0)

/-- `M[k]·F·C(2k, k) = (2k)!·A[w][k]`. -/
def checkMom (A : List (List ℕ)) (M : List ℕ) (F w K : ℕ) : Bool :=
  allTo (K + 1) fun k =>
    decide (M.getD k 0 * F * (2 * k).choose k = (2 * k).factorial * (A.getD w []).getD k 0)

theorem sigmaN_cast (j l : ℕ) : (sigmaN j (2 * l) : ℝ) = sigmaR j (2 * l) := by
  unfold sigmaN sigmaR
  rw [sumTo_eq]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  congr 1
  rcases le_total (2 * m) j with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_add, Nat.cast_sub h]
    push_cast
    rw [← (even_two_mul l).neg_pow]
    ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, add_zero, Nat.cast_sub h]
    push_cast
    ring

theorem coeff_neg_one_pow_mul (m n : ℕ) (f : PowerSeries ℝ) :
    PowerSeries.coeff n ((-1) ^ m * f) = (-1) ^ m * PowerSeries.coeff n f := by
  rcases Nat.even_or_odd m with h | h
  · simp [h.neg_one_pow]
  · simp [h.neg_one_pow]

theorem sum_antidiagonal_lt {M : Type*} [AddCommMonoid M] (s : ℕ) (g : ℕ × ℕ → M) :
    ∑ a ∈ antidiagonal s with a.1 < s, g a = ∑ i ∈ range s, g (i, s - i) := by
  rw [sum_filter, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, add_zero]
  exact sum_congr rfl fun i hi => by simp [mem_range.1 hi]

theorem sum_range_even (k : ℕ) (g : ℕ → ℝ) (h : ∀ m < 2 * k + 1, Odd m → g m = 0) :
    ∑ m ∈ range (2 * k + 1), g m = ∑ l ∈ range (k + 1), g (2 * l) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      ih fun m hm => h m (by omega), h (2 * k + 1) (by omega) ⟨k, rfl⟩, sum_range_succ (n := k + 1)]
    ring_nf

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
theorem esS_zero (y : Fin d → ℝ) : esS y 0 = 1 := by
  unfold esS
  rw [powersetCard_zero, sum_singleton, prod_empty]

omit [NeZero d] in
/-- Newton's identity on the even coefficients. The odd coefficients of the power sums
vanish. -/
theorem newton_even (y : Fin d → ℝ) (s k : ℕ) :
    (s : ℝ) * PowerSeries.coeff (2 * k) (esS y s) =
      ∑ i ∈ range s, (-1 : ℝ) ^ (s + 1 + i) * ∑ l ∈ range (k + 1),
        PowerSeries.coeff (2 * l) (esS y i) * PowerSeries.coeff (2 * (k - l)) (psS y (s - i)) := by
  have h := congrArg (PowerSeries.coeff (2 * k)) (newton_esS y s)
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, coeff_neg_one_pow_mul, map_sum,
    sum_antidiagonal_lt, mul_sum] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, coeff_neg_one_pow_mul, ← mul_assoc, ← pow_add, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_range_even k (fun m => PowerSeries.coeff m (esS y i) *
      PowerSeries.coeff (2 * k - m) (psS y (s - i)))]
  · congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [Nat.mul_sub]
  · intro m hm hodd
    have ho : Odd (2 * k - m) := by
      obtain ⟨r, hr⟩ := hodd
      exact ⟨k - r - 1, by omega⟩
    rw [coeff_psS, sigmaR_odd _ ho]
    simp

/-- A table that passes the three checks is the table of `F·[X^(2k)] e_s` for `y_i =
2cos(πi/d)`. -/
theorem table_spec (A B : List (List ℕ)) (F w K : ℕ) (hF : 0 < F) (hK : K < d)
    (h0 : checkRow0 A F K = true) (hB : checkB B d F w K = true)
    (hT : checkTable A B F w K = true) :
    ∀ s ≤ w, ∀ k ≤ K, (((A.getD s []).getD k 0 : ℕ) : ℝ) =
      F * PowerSeries.coeff (2 * k) (esS (yv d) s) := by
  have hFr : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
  have hBr : ∀ j ≤ w, ∀ l ≤ K, (((B.getD j []).getD l 0 : ℕ) : ℝ) =
      F * PowerSeries.coeff (2 * l) (psS (yv d) j) := by
    intro j hj l hl
    have h := (allTo_iff _ _).1 ((allTo_iff _ _).1 hB j (by omega)) l (by omega)
    simp only [decide_eq_true_eq] at h
    have hr : (((B.getD j []).getD l 0 : ℕ) : ℝ) * ((2 * l).factorial : ℝ) =
        sigmaR j (2 * l) * (d * ((2 * l).choose l : ℝ)) * F := by
      rw [← sigmaN_cast]
      exact_mod_cast h
    rw [coeff_psS, sum_yv_pow (by omega : l < d)]
    have hne : ((2 * l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    field_simp
    linear_combination hr
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs k hk
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have h := (allTo_iff _ _).1 h0 k (by omega)
      simp only [decide_eq_true_eq] at h
      rw [h, esS_zero, PowerSeries.coeff_one]
      by_cases hk0 : k = 0 <;> simp [hk0]
    · have h := (allTo_iff _ _).1 ((allTo_iff _ _).1 hT s (by omega)) k (by omega)
      simp only [decide_eq_true_eq] at h
      have hcast : (s : ℝ) * F * (((A.getD s []).getD k 0 : ℕ) : ℝ) =
          ∑ i ∈ range s, (-1 : ℝ) ^ (s + 1 + i) * ∑ l ∈ range (k + 1),
            (((A.getD i []).getD l 0 : ℕ) : ℝ) * (((B.getD (s - i) []).getD (k - l) 0 : ℕ) : ℝ) := by
        have h' : ((s * F * (A.getD s []).getD k 0 + rowNeg A B s k : ℕ) : ℝ) =
            ((rowPos A B s k : ℕ) : ℝ) := by exact_mod_cast h
        simp only [rowNeg, rowPos, sumTo_eq, cdot] at h'
        push_cast at h'
        rw [eq_sub_of_add_eq h', ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rcases Nat.even_or_odd (s + 1 + i) with he | ho
        · have hmod : (s + 1 + i) % 2 = 0 := Nat.even_iff.1 he
          simp [hmod, he.neg_one_pow]
        · have hmod : (s + 1 + i) % 2 = 1 := Nat.odd_iff.1 ho
          simp [hmod, ho.neg_one_pow]
      have hsub : ∑ i ∈ range s, (-1 : ℝ) ^ (s + 1 + i) * ∑ l ∈ range (k + 1),
          (((A.getD i []).getD l 0 : ℕ) : ℝ) * (((B.getD (s - i) []).getD (k - l) 0 : ℕ) : ℝ) =
          F * F * ((s : ℝ) * PowerSeries.coeff (2 * k) (esS (yv d) s)) := by
        rw [newton_even, mul_sum]
        refine sum_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        have hin : ∑ l ∈ range (k + 1), (((A.getD i []).getD l 0 : ℕ) : ℝ) *
            (((B.getD (s - i) []).getD (k - l) 0 : ℕ) : ℝ) =
            F * F * ∑ l ∈ range (k + 1), PowerSeries.coeff (2 * l) (esS (yv d) i) *
              PowerSeries.coeff (2 * (k - l)) (psS (yv d) (s - i)) := by
          rw [mul_sum]
          refine sum_congr rfl fun l hl => ?_
          have hl' := mem_range.1 hl
          rw [ih i hi' (by omega) l (by omega), hBr (s - i) (by omega) (k - l) (by omega)]
          ring
        rw [hin]
        ring
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hpos.ne'
      refine mul_left_cancel₀ (mul_ne_zero hs0 hFr) ?_
      rw [hcast, hsub]
      ring

/-- The moments of `|c(ζ)|²` over the shell from a checked table. -/
theorem momentSum_eq (A B : List (List ℕ)) (M : List ℕ) (F w K : ℕ) (hF : 0 < F) (hK : K < d)
    (h0 : checkRow0 A F K = true) (hB : checkB B d F w K = true)
    (hT : checkTable A B F w K = true) (hM : checkMom A M F w K = true) :
    ∀ k ≤ K, momentSum d w k = ((M.getD k 0 : ℕ) : ℝ) := by
  intro k hk
  have ht := table_spec A B F w K hF hK h0 hB hT w le_rfl k hk
  have hm := (allTo_iff _ _).1 hM k (by omega)
  simp only [decide_eq_true_eq] at hm
  have hm' : ((M.getD k 0 : ℕ) : ℝ) * F * ((2 * k).choose k : ℝ) =
      ((2 * k).factorial : ℝ) * (((A.getD w []).getD k 0 : ℕ) : ℝ) := by exact_mod_cast hm
  have hp := sum_shell_proj_pow w (by omega : k < d)
  rw [sum_shell_pow] at hp
  have hFr : (F : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hF.ne'
  have hc : ((2 * k).choose k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  refine mul_left_cancel₀ (mul_ne_zero hFr hc) ?_
  linear_combination (-(F : ℝ)) * hp - ((2 * k).factorial : ℝ) * ht - hm'

end Table

/-! ### The certificate at `d = 128`, weight 31 -/

section Alpha

def moments : List ℕ :=
  [1046949673839956231392050469602223718400, 32455439889038643173153564557668935270400, 1972115193887489837537213052689221838438400, 176165827725898594925070002103428405683814400, 20564012009646081671814350943334383818794598400, 2940839240510804531018279200829644635384473190400, 494648739617655351017657051120072450870264274616320, 95141164657035234080728620742861832826326117074862080, 20499997004607430809235010872310625205558977086028251136, 4871252038780473794126663731424187127762050386454802071552, 1260855483177662624116941620383727189014107587078677698969600, 351964491833722361518537972416935911200383343958698339818536960, 105093766559535586020979099627243056771532919388080593613101203456, 33336271531332092837684274037018658523610062931963498153835440898048, 11168357520222851910394533798992834990916158869901999597172328176287744, 3932091983162869500989528467474971216453290498941217877557751527872921600, 1448572965908534911542491451798477737480598183976788118103332420071484030976, 556285385196337081260039673557634180444892011545093322602571435736832113901568, 221947959802521915892451118440913699813327559499519651734232787048245570851307520, 91732285653027987487072110255553583660763529205052254977667787030420398887634206720, 39171705209032606177152521368798965179491764440810007940334290119270583375146705223680, 17241836304597555505867884060975739616460953542180159594146215465977746815437469145628672, 7806208785078563116699362876450491295275150225342152026078748497953642539149111697514430464, 3628413376749097015269802506241118513431640992364446889078420492969855767938606825951157288960, 1728485490833214633634889684937608779277958251619005004643243462349876070920667121028852644577280, 842573930153933354653357731121471130263445077447066758753891095088710158990829358229392385166540800, 419686387025708265523875960150987332231724927511851609703958221968049628105990393006537977057373061120, 213329575545746178238410651216770194315288860651466649024741777692770942067115060883623456339399257620480, 110527114578959550965127119413015026316940368779979745223065244948172965249920559941999660149075176478212096, 58304601438763882289002554651426466334300934843165196936159885336023512999984867480879480006968490193376509952, 31283525586259731749020928288062997402942683246155808362523313608434378903880921125050531642679067376291036528640]

def esTable : List (List ℕ) :=
  [[8320987112741390144276341183223364380754172606361245952449277696409600000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 532543175215448969233685835726295320368267046807119740956753772570214400000000000000, 59171463912827663248187315080699480040918560756346637884083752507801600000000000000, 3698216494551728953011707192543717502557410047271664867755234531737600000000000000, 147928659782069158120468287701748700102296401890866594710209381269504000000000000, 4109129438390809947790785769493019447286011163635183186394705035264000000000000, 83859784456955305056954811622306519332367574768064962987647041536000000000000, 1310309132139926641514918931598539364568243355751015046681985024000000000000, 16176655952344773352036036192574560056398066120382901810888704000000000000, 161766559523447733520360361925745600563980661203829018108887040000000000, 1336913715069815979507110429138393393090749266147347257098240000000000, 9284123021318166524354933535683287452019092126023244840960000000000, 54935639179397435055354636305818268946858533290078371840000000000, 280283873364272627833442021968460555851319047398359040000000000, 1245706103841211679259742319859824692672529099548262400000000, 4866039468129733122108368436952440205752066795110400000000, 16837506810137484851586049954852734275958708633600000000, 51967613611535447072796450477940537888761446400000000, 143954608342203454495281026254682930439782400000000, 359886520855508636238202565636707326099456000000, 816069208289135229565085182849676476416000000, 1686093405556064523894804096796852224000000, 3187322127705225943090366912659456000000, 5533545360599350595642998112256000000, 8853672576958960953028796979609600, 13097148782483670048859167129600, 17965910538386378667845222400, 22915702217329564627353600, 27248159592544072089600, 30275732880604524544],
   [270531933009448076370712404548958022747079659778016828406030916465668915200000000000000, 541063866018896152741424809097916045494159319556033656812061832931337830400000000000000, 404732813163741216617601235151984443479882955573411003127132867153362944000000000000000, 149585460771628332691417532524008285543442121592044300570963726339722444800000000000000, 32662648079880870112999397924546112982587045537503344112014231384306483200000000000000, 4695847376122003355376145324804310736047296981623669182480886599019134976000000000000, 477579459847533495372036285273556692241369361482335530655538198018523136000000000000, 36152288518531259831273447109622829710260990952811877803826590194335744000000000000, 2115614642280068435976855987607548869716969176248742886252359563870208000000000000, 98552846938598634555328918863587681336873261448415308107655520714752000000000000, 3740767570368776644836902782144665625329759520394720052678596178739200000000000, 117913308357302599814069174653049816412466508843558058599555593666560000000000, 3135650903873349190975157084918353399890766958792634150688496025600000000000, 71291207763481216233161029706565256155378121982207335609789317120000000000, 1401617547700270562142717557359660062598742140853277252523130880000000000, 24064764336965839356242023711301812712236764999348212303344435200000000, 363935015172796788098668703958109401506066647736705843252428800000000, 4884757077351501236814058832532178125546366397853282913484800000000, 58580886359777471787067744904682580539677634478604078284800000000, 631493570988326223231761878986649475005322478881026867200000000, 6152116074456674655600594670567086936877187702647160832000000, 54430171546386658037633308608388024324581889029439488000000, 439275511143399432434561097231559495340950969909248000000, 3246908353252826799858384297759729656725826961408000000, 22062000676385230210962096218845368718649720832000000, 138273184750992031994110664880110947907542607462400, 801883050493375857674950361704744891726587494400, 4315430525728874232167037039781747659217305600, 21609589684682578867064923486470985167667200, 100940668895253746034121642405853449420800, 440857228975968191908104522208427114496],
   [22724682372793638415139841982112473910754691421353413586106596983116188876800000000000000, 68174047118380915245419525946337421732264074264060240758319790949348566630400000000000000, 84949157137667557776280629771715724323864486238484512598457534785310320230400000000000000, 58258093195869255438288295685113802867006941852511671181705035704091174502400000000000000, 24910283942475775605622324792419500430156090070370400262971527528558729625600000000000000, 7227132188270714524214333321051688459816544317692878298662907471637403140096000000000000, 1511931346532738820949549698279221202412838686581540496356148108744212873216000000000000, 238579875509311146624610196410162974905220513497894869769530439596052054016000000000000, 29390560525412616224249600701402939821494230082201696763152423027554123776000000000000, 2903968684924794842330750059418359979904328118544110985165162659060908032000000000000, 235199702360041594340306676891798309757576260662878277017644271211579965440000000000, 15896749939995686798380751928779352470412443296990895936800063110764298240000000000, 910118849320666785240976265534283476695862333402015849978173028019732480000000000, 44700379781119179715887785630836071036351527260311766926438261892055040000000000, 1904032760554798275091141854761504530379004323695773812509378860810240000000000, 71005124437763186487705506558353803580167930531317820092228098955673600000000, 2337491593064254960381904684558722228258451401209529233160070076825600000000, 68427161224316225709970270670511080851191921947084151095421409689600000000, 1792864711726665549293109085077724787702379422022093467595413913600000000, 42289626207111092255402191842270264171519051158404437816587059200000000, 902740106962428038356855984501739110231522471355334430908481536000000, 17522400076344090376726366934654835368316624812540755577929728000000, 310598430487760635086470502782357779146367230181952553222144000000, 5047661802685052983765630917834726314768554590680559648768000000, 75480533774037753703570087539010488148518563723711152128000000, 1042021447951365303219841411545668904197363731753124914790400, 13321338117682782934352448951761968196313325710098851430400, 158154873892292768554129050498851745896803400097752678400, 1748344142956048217876127111438036920482252548572774400, 18040479426745826469389145188480034753593092418764800, 174157513320616481404434317851082601827562527932416],
   [1420292648299602400946240123882029619422168213834588349131662311444761804800000000000000000, 5681170593198409603784960495528118477688672855338353396526649245779047219200000000000000000, 9908498318058643521561958659523450730771976672893269900241360692441409126400000000000000000, 10010391578916532757675337216092415235402438434515698810677752914259843481600000000000000000, 6595369710651597000969454513524925444320864619023908951835743222024581939200000000000000000, 3040542241170545067753814677869965377757011701661883764732251166064087400448000000000000000, 1031575167779450076242683067913169942356965598337207258655132116989493106442240000000000000, 267731730452433163204977920531738149580680518875281867223701066626736922296320000000000000, 54804259411933292295482766964017680442406985760595547703723132413814559997952000000000000, 9068109633604179027513221736254873422813284870829185963801742743858604670976000000000000, 1237486399086201512934884925792140793876371437506103387484782210835879559168000000000000, 141626367355053260716010656097946043306095599815258762943622477761808747724800000000000, 13786262715467915419411870440856781644048555633248230264567171598189991034880000000000, 1155235037852995356157920091762568294250765560034952342063699885050801684480000000000, 84202054148303761191463997334908267199234150002780112422245091530537697280000000000, 5386805467971481763754260968298983686052228946744713442472861475610296320000000000, 304893759775327594529203660645611112124462358838700444897205470476055347200000000, 15375604614155835377656504258678206382215520512312672737116664636846899200000000, 695198952366636784572019296178252987965927941408037859379373409094860800000000, 28341695365616831301188399586885160333244501733995047024309742390476800000000, 1047103458479554577281458384389092808039448465899405866038752591216640000000, 35221000103664599438935198027450288950182639499378546928825971769344000000, 1083140635604999065770438133225203083439226525084366101357860487168000000, 30570752719532052447623404309133216036997711983814554284260851712000000, 794686704690972011208527018224674082516560452515903343595356160000000, 19088165088909306368130598431826715433808650096956310916222156800000, 424926552106482795313527283875250579957010847862867983907946496000, 8791295262085406114754128790942811754248010957187765887827968000, 169474320541933843690473081685451696223595042387765693828300800, 3051499144588877297558597159990348031768454431224732477030400, 51434946084425190632458405080937660132876891438807756308480],
   [70446515355660279086933510144548669123339543406195582116930450647660185518080000000000000000, 352232576778301395434667550722743345616697717030977910584652253238300927590400000000000000000, 789749812894656081496232953293709981609091928539928819204564796138631410483200000000000000000, 1056312524104831678216256952747054683235026771262409915141331374486076994355200000000000000000, 947874906734616691651086785153579201199474421935149161098289225150748845670400000000000000000, 609906443283285018799340056244688499881329499289452841809324010672013753450496000000000000000, 294364367895621112391402029110827924864830969354871097950221946882957328588472320000000000000, 110239914585821526092512587415526069625688689467992393035413862296181868320522240000000000000, 32910390814242471364236971890238926525459351009183796245016117577035231564660736000000000000, 8006552708489950559031397204924360697318315424012624901594571512583674826588160000000000000, 1616758903175073857525803101617219310192127574707236800888572253676239000174592000000000000, 275199548304544074461599635892731936058652546501481625188295997012479769051136000000000000, 40010626985412542715351518562001143512365345171739405363244113830905712465674240000000000, 5025201546374873882825000181817629684497312962229749273236270121221025966325760000000000, 550630704757108046417279264403399910748624704731753497653056799002978617917440000000000, 53093797703127227774198287890549497298993117038607762860855108789534069882880000000000, 4539535561211506847990530435881067506413439955247324890717907321025300371865600000000, 346500004738629407755890605774335940213534484972974943040781563750693365350400000000, 23754648555781688566364822773852333294288455492767804570255739577921909555200000000, 1470660792033354388468051626208750774121944735072696890117770982516483686400000000, 82629135379820520806050199807158327707674342784682156336036344820263813120000000, 4232072191791028840048246608674755138124287115974187155328221545674833920000000, 198401136984843332997863665076864791397829826591482427618802433433534464000000, 8545344314095488824217085921092645165724419023216833131457124694491136000000, 339313663771988684805428641074844824941188912783950495792067064365056000000, 12460506701449939773562501743090360796976949941391408984620848203694080000, 424429844498340485886652451981068861998419125577793338073674568695808000, 13446010337256791329557712714188578482479602623121871980296020688896000, 397189236610087051434628048900018971743991205060185629766596552294400, 10965872823313054157956628191903664111460489175910662505583968256000, 283588790666424528358787363782480455588405391688543179153245143040],
   [2888307129582071442564273915926495434056921279654018866794148476554067606241280000000000000000, 17329842777492428655385643495558972604341527677924113200764890859324405637447680000000000000000, 47486498319428072221056723909090728081187808125335365306032929283818056392376320000000000000000, 79113840431282145865093865056716289632068321455300107332975678481150261256519680000000000000000, 90113305277972024237164034562813067019359209018236984582221735734068951415521280000000000000000, 74908836833013522378845793149506864045189987494734011743865808011844119205983027200000000000000, 47433111747152152538329821604269013600903867371153953789700914156971333738939023360000000000000, 23605153015204681584928540749734847485476927287287822740759509463257320089882460160000000000000, 9460799747640486977646770004015059039683474109317015295734270851642554230398517248000000000000, 3115398564623060484769844717693070668264215883707440779776772063366012596603846656000000000000, 857081880141483375102602093441885036254585256867424506428915692479951261241704448000000000000, 199815395430639628481584783490716068518868931013616289926388995407738466124745932800000000000, 39961971293858051825516114567871004744019189008062241600355487338077317839003320320000000000, 6929306843173270726857061095906594470153352590488682659984583956034697642104586240000000000, 1051465882962466760934650386340448422976276404648688080682942734718069712953016320000000000, 140773754635210726270427638794208969205042752400617081557271504260531852127764480000000000, 16750443519911650723512370830812829946253303111322984129284653857364135308479692800000000, 1782898636661559418236154483808984021228735649440734434728890527956004863842713600000000, 170746368183717423694664443539690003587038962590087423033324363869367656513536000000000, 14790469816972611935046357127522003256408375010124441971736408760439030153216000000000, 1164355974800418314242727451919608234694376547260089768849016102979157685698560000000, 83665263009811871999014048424054223771206014557141409387198662486068469694464000000, 5509100032005345258495565402895046879093737461004904097414643081255061553152000000, 333634271250444427564690076131306304183102386145459149697671551650805841920000000, 18645254671463333441535650565039224096066139435024266781854484281646120960000000, 964529978429866888820371982506893283699291449395691284872765082150539100160000, 46318669511970941815057876117765410452002331613640598859305886759637745664000, 2070351702100004159326754581572047504337902577363646159944771183694577664000, 86348599412732332355151900935953985167347256362999805022776302962422579200, 3368166147974467737457495674948685057197202809069303568171710519076454400, 123139689099603283637973307244966522944602129859387732815123651357573120],
   [100678134231146490283668976498009269415698398890797229071110318325598927988981760000000000000000, 704746939618025431985682835486064885909888792235580603497772228279192495922872320000000000000000, 2282103771007188652788283984989324286066470596904586796759518337636361527151820800000000000000000, 4553263309137544452192713315271843977447988852547422451163756310397871202332835840000000000000000, 6294484979436962957507624167158940834467558661196292359496773305456057091107061760000000000000000, 6432801108592359189453257757661390153487059405782947773580469230322473237752892620800000000000000, 5067833480840236211331123729999693279206056917685767001366298873731672455107397550080000000000000, 3171183980086812332091680573540822666567018846689930897590116893831117553599198003200000000000000, 1612758862469956473022088535850926984645731317799617674250466384356016897351183499264000000000000, 679056229490545657353571071896330054241921833050950660149096034022044483009103527936000000000000, 240397462834557527758876875485555335134919841506992355886629919381942664023827808256000000000000, 72501704081485635014182689368897774624116136545340058400154873250864121647123451084800000000000, 18840538044967078443354294842288188992866362943195022258555837559215697725281701724160000000000, 4260631386550160374533388854042974195181541804136526803400040680339468402276748492800000000000, 845833437214379793913642536167988023295641108701790285545940325865469840669288693760000000000, 148556064860582734395035554407510567593204570566947177289926367353250652889116835840000000000, 23242946697931227466520858094012932630127164155264515140279660112684214049841768038400000000, 3259700511997539353996297349165670248537252985322061679639574778556121505853341696000000000, 412073000559022930494003414575110622207871842554896244826130045258199553564422963200000000, 47192708133584728650534838980760485633205154329669606599003902891257366585540608000000000, 4918975070215985977481587026201185381856135373393013245987559915661879105426554880000000, 468590798930271668605670007852907253072838820853461313870133812255542865175773184000000, 40954332269214863191044949501619571932912151056210946327676571385273171528646656000000, 3295533100873057693663159136640752910363648206381368626303834039511999504711680000000, 244954088931385395045005195210835143545341455413329350288291214976067539304448000000, 16868801819841785857658536093777229295671286657639105730263831059263218442567680000, 1079286906320785706346098167693794564540594835640743379856287045438109281943552000, 64323608893166855756563409783098767411837746375285082965744161778925274398720000, 3579612655799771704408977199016758251626955924742395243541472482283876489625600, 186430165623818680652898487203013852768490112138570126188598727657298617958400, 9106066424923795225687021078653237332671816670620691817401936155730238504960],
   [3045513560492181331080986539064780399824876566446616179401087129349367571666698240000000000000000, 24364108483937450648647892312518243198599012531572929435208697034794940573333585920000000000000000, 91029680910459215218767125214881152738072688553002795409500210574883459071234539520000000000000000, 211624557330298346491492803918356184143211720396724447447726985268105135618596536320000000000000000, 344268263426905320265660495858621186648970255156869195166838900817772866548352942080000000000000000, 418069059353180606945980574470856929376681059896389131560532842368742524525153668300800000000000000, 395004332093399052080813172220753676812532147943325161670231497934513087935207325040640000000000000, 298987901622133916170539575216025777284281098654093593335178490292157299051139023503360000000000000, 185355484759263646891645657368934463890607932342680659495919018559356816791523664330752000000000000, 95784842983968583164805767826999597823907685611709338659597029944536080454811629125632000000000000, 41863330125340123498217692204524766629988176303510717036849317849670896929942492151808000000000000, 15666098395218852523136030588205333968369310268692698517689042369393426982248151357849600000000000, 5073325218699718114201855559254866873761030486484620797214911569624983581633119812321280000000000, 1435050561890551035479414303523350205869313042449431268979787779684781625383705211043840000000000, 357480382780061621619430380649889302589645800197235959497803935208238374109752621793280000000000, 78999460786806125828942604424846220374111656247799911852911873479607903296149593784320000000000, 15589355022341651110947014953865605856437795542612053833862714823633217881934797157171200000000, 2763287887571584957176629228554982471902289266800321771914148359300571153100875340185600000000, 442318862986577035163023125321398815603555418000795957896259528138970585001694016307200000000, 64248225628047809135326442973025277756158576643269549678560747778670953740238218854400000000, 8505946778808780355286442770380576663768281967875147687539394467345581172057796771840000000, 1030568020002319345977502002396580104367264674921407469794821864256839777221919899648000000, 114692797360304450667265460048595558166362644270782485592546834084744728142097154048000000, 11764864252381478083452653532070959823879256158353078680251422195274318444102680576000000, 1115839414054109969236292843604807831028732235958915619851276932360256763635695616000000, 98141399193433033869618391149628793948926399735535879573730484516132572865348239360000, 8026383633012889172870752965450851616276352010823181396014395796267361955066413056000, 611934277203358786060878498585401084865685105812246786378554135560840220019523584000, 43594694085325446652392152836512546818949691007636046854652424004104009454243020800, 2908485902891452642776167095642879831032139537982271252080666677704187464961228800, 182097968043580412276703080391146112548107384974205704287916893871441778814484480],
   [81213694946458168828826307708394143995330041771909764784028990115983135244445286400000000000000000, 730923254518123519459436769375547295957970375947187883056260911043848217200007577600000000000000000, 3094913229268668681805607265603941404735421808390553418216569330030152588970898227200000000000000000, 8215852356286282980870497597326935933196862552559477799244161084745057683754503372800000000000000000, 15378447953165036474389293774945701667641953625470830415315856302965840155319572889600000000000000000, 21650484981662041812698685823920726451239583522419349985911781544333140929912183455744000000000000000, 23889139425502195425458612056295006843646398266902126538244619228768746968521090866872320000000000000, 21263881052361560805538748095703368587037641828433245950568871246442405977389875236700160000000000000, 15602004520830196294563714844733695723968778089768245488998813398033955602538807045390336000000000000, 9598514657990456848774799561971937744919102952232211011761429238917080167339220982038528000000000000, 5020598840736373224633245506781352726515446913607757991043676071450603372374250208886784000000000000, 2259010373115805328841714860485358141444773564322716759846471594330786017361054814070374400000000000, 883204658005233019167758304586182610027468625817449965693143013739576767315031785042083840000000000, 302691645084786558677072845238159196345272822699058198796987687876936274292464658142986240000000000, 91644673330468366194490865828598750733306152327182783370850101186256589316644978861015040000000000, 24682448367488717612651278462624657417820539531081513173787345264881640842667167276072960000000000, 5950359081388201967562127122326301595177819626133450562405117469180676002780183065631129600000000, 1291249240190816694894256397195941705276413991356552374355312809729219724247317756877209600000000, 253513573501021224066579694248972632672664025755610061918363419138672066311217750632038400000000, 45241014694525918662760289408248802278600778162042514266967496640501977698581231330918400000000, 7369651435246088818362658057238150544761058333568232470769591173932789035769255186923520000000, 1100111600437366667492886930003543171606545754312656324361289062061242985385148266053632000000, 151028522796008633826958434805611194368471001098992119094619827450490610463607382605824000000, 19131600907001840873468853889311266568870246638536680554355881528473856531823209742336000000, 2243079597802438089296950559235632326538365909097592961482471633331421338060707594240000000, 244103712369912343165810450125295346488816342463516836956869933000344961241995594956800000, 24722349454304848168512401602737211698327269305003434246791245519415858260185792380928000, 2335944807711205123972043484451919673541155151352600897209829675826326027368591785984000, 206392836340978276745246056980973948225470804342796124897522460669529131665380501094400, 17089290008992568306987682759170600178028316577082628162410962389491212681917182771200, 1328712795787518262985066527874051526294494273872728878030769155279566447353806192640],
   [1932885939725704418126066123459780627088854994171452401859889964760398618817797816320000000000000000, 19328859397257044181260661234597806270888549941714524018598899647603986188177978163200000000000000000, 91469641714578610653052420488136075344913531613940385316361721954409414953503660441600000000000000000, 273005342177880771008112086589104973260914042221381693575031177524863300981579422105600000000000000000, 578020106554693654927323255962664506338010222516468854372463982387653463229670306611200000000000000000, 926017461272995436704751296632894514686341760118763967028998910268327083447608428986368000000000000000, 1169575812992638957037371135761234644550282892903795971200650784999134693853474447960309760000000000000, 1198415974473212069131628976819430611400351859370292706063304493590886708384883627545067520000000000000, 1017685085797353548416616699810806179654398561487549483244611667189987461710732198148046848000000000000, 728245720897198776810415805939479990970182846159453927410149308538158118474256313441320960000000000000, 445110316506468772281437996189321055948165079024169327041658106314674493740015033113378816000000000000, 235008086161891125118025889619388428242466117787112150565762872966963247827749173148516352000000000000, 108220869733978144510562529547958167540762418408570125276983192157948161684789155105939128320000000000, 43832348839611840090288842949841435599494405675829272823321742915195100284792571708288532480000000000, 15730612256771009249853505465142947678727898834021063078326065137239725817533057803925585920000000000, 5035300769641801991483032419647466811726703785924773424396510820045225225856221802072637440000000000, 1446122600298727391996883893144354541649083179729026992575955017645789687087259178322676940800000000, 374636108556999812649414736772612080304789504564387498672435728222965197304680045398405939200000000, 87973645198028666204637254386082227447372578405717944765735145297404794721144397150919065600000000, 18808928924653190843249758285976230986465713481236303464072842409391305956669701909328691200000000, 3676320380926694469674220234006123829504934595842638115323527479107228266742299307970396160000000, 659367941587332518762519046018140348904503227594702258707962439845340187293967800839700480000000, 108895248796514827944568194083153157607839517976878515030712533364257530198228327152484352000000, 16612912852129284424433516470011556422225827649415816216090785514179926040521550518550528000000, 2348156005363581738503950563114063504047442714699209037377010264314145141096411392114688000000, 308354705723991156495406090508150225318760699093914248186309520292734733112277348269424640000, 37716671677150103301459299608786852543763585936998561473103887749293917720028993283948544000, 4307430322999171747199156347821077995141888447855217051576509595853738260701457581867008000, 460342857508310456756854281619098163044377152748587268065241468420093871754190519481139200, 46135810324793597929954908848298706598778490522163983161896022782982569417676014223360000, 4344586293900556257229255391410243533239752558357005118833764669629462146961145300254720],
   [41469189252296931152522873194228020726633616238587524258084911971223097640090934968320000000000000000, 456161081775266242677751605136508227992969778624462766838934031683454074041000284651520000000000000000, 2385866130466303950383437037101776302711261224025979471439070319257750934501845977006080000000000000000, 7908687766640426346967921365782064240664640297949538525595315811341284795933501654302720000000000000000, 18688239747104543761617628598387374868067836262466241582434638530998682994342602546872320000000000000000, 33578463106837697916230098265165352377930652826028388423885063898298486262801175172402380800000000000000, 47794697945982459064112473346745827944803892530957805901719302067485338791291742515290439680000000000000, 55450455031869700562188024416879688773841345822715931105589799729661015316989555466599137280000000000000, 53556473476589961850003943419834491736735189463144770985659707215023635656653711437635518464000000000000, 43775384289114998865143812524722362642377739022504408778118699704612688017799057843156942848000000000000, 30683683012277362616220027765018434676517177417616429653769701285165717690883936791031709696000000000000, 18647338368372787521955684412844093496109828843849254565306640362100650723798558555362453094400000000000, 9917762390885768576610236654033703114874628321815196015224201758612861617594833859153504501760000000000, 4653818514342972817334686983131087312311458525335042784525912051884159643080821652784383262720000000000, 1940392787291698959340458496952199938944075405264569010992942089265013340463072636963662069760000000000, 723432011733881552138708094489470719123450435267690241713715295000660389123885807740869672960000000000, 242546878137768518108898501743227769835233189922303289992522700045151306820457918471130736230400000000, 73503773531770443633305877889819160242558433694673353724811170044157561298633882708287999180800000000, 20228538934167607830469415535203535684626347474102715662682951694538515818048662482991448064000000000, 5077051051798233150252428793549418296913214560796689669167397005797616414790420610873819136000000000, 1166675672312353215781011313511499291432498689143730205956586673819353170889344231232377978880000000, 246346353781360055154252787717310789215698742658029077554718220101923361219425053920316096512000000, 47956415154848653604237637703960053276261956489820964637348230185371617588346427117441908736000000, 8633625723445676876857370461803396111834876055390888724600353060115911789171720105387622400000000, 1441557980952959348483042545365518651477984179336662884711663278423283246120909866071490560000000, 223833152505512685628061111911815348451842106528244753300971083611125780286806998289597071360000, 32400663433049221843560489958746697666450637651250954180287805380289473683801500883020152832000, 4382625807414926380640733789153183613753158977132134877884907639752706053519764273770790912000, 555157294611229782018577172679820449047093514617662997543734680203094296572918999501347225600, 65991964036025559364063159303197764901885221416931397477441617593890972270180913607029555200, 7375620809896023914345890223265247355313953729767588139961184398477758016911171460645519360],
   [808649190419790157474196027287446404169355516652456723032655783438850403981773231882240000000000000000, 9703790285037481889690352327449356850032266199829480676391869401266204847781278782586880000000000000000, 55586672695785575391730167859995331562192705987212182614764448735599716746148663892377600000000000000000, 202616499512427421504243174669209405584313267826010836240392261706578516970383201596866560000000000000000, 528622293716220919020492007571367738507377859710779138472657007840072874210775137926512640000000000000000, 1052944318855771665061478891884041014872306113844569198482294559776875575060640635412493107200000000000000, 1668148434715683325195633412801349614015555381075070704924723437293476264960266669866080010240000000000000, 2162605765450764725643780828594026204650407478389147978523206652506479367862410142088272281600000000000000, 2342907955895121288467412791415675335156433211431877724391990618200996901969958401253469847552000000000000, 2155904599904518140435072540883169842373296783476118289828786608215561946076738465307996192768000000000000, 1707134382020367747677573075509405905942166709531832120632076018188400259317339941932942491648000000000000, 1175849863088455710401597827331908124851762328880751983384559067053255927258525144218494985830400000000000, 710954503507087583565437887450066829872158630063724771814844122265988290828211124415998334074880000000000, 380321419565212494242938684262816845825264124703357621555788417850348419637783185342045198745600000000000, 181245367448765470013948830856176071261185396303609864223285464387076411309027087448637366599680000000000, 77417514872483334935815943607810071259181144407038200625536698281244433364536395774855248609280000000000, 29801643961157098389997096612731057273155599492151532873278774500332131364783370102375963636531200000000, 10389925558609535717881331120847995383094815831367885309529075255016077526008205197146383712256000000000, 3295367640707807365097074609315111556395502603144708917931298069941216182254697581670611655065600000000, 954763007204588427404969008688981959575072971845279824984065026660459054790201335912895348736000000000, 253643406772604106490323951179381904021514966492040434398577419819641678745718687425224968765440000000, 62000697190942289575438311128541904210360800178389320190443926301549062515588953553490245844992000000, 13989771952029921372909291366786580420627226467903504267996737603279852169872957152232795537408000000, 2922546535791985798746329341111274132091456414108349381299321902893931904088240696044740935680000000, 566832388826799114273775821173604821863519686622102768386849657436347913419324215181761839104000000, 102332818549432100374190359283256888956932848783431921404327862574714871325072424598473812213760000, 17238266733476090453152839026893594884696212962545874982161446418275022127743628952718075232256000, 2715660202862714452593211031343300773738858705668949289445813664182926884833910327072690012160000, 400944845870137654146242606450444296644553256691202652887847594660702681161882631482555288780800, 55589159025018512097514102875698850340068504544365226043665788947537219040104292679322645299200, 7251203309031010833085801949936513228687434110330554740858664980232997416215149660426291118080],
   [14431277859799332041077959871591351212868498451028458441813549365985637978751645368975360000000000000000, 187606612177391316534013478330687565767290479863369959743576141757813293723771389796679680000000000000000, 1168109673852536878340717779448749548271535015369762170608132551929061905606867925052948480000000000000000, 4643673989562301644401728631288040191423219976968063918263622317214885610419518125354516480000000000000000, 13258283160739343912074551006312818108513187655328485559567786065596709492875422604585861120000000000000000, 28999100913466933537772329868892177345628053862577040770149739915271018985494088240608785203200000000000000, 50620054084678569270074855567291838027505276745815701210141980958765607945900227433804930744320000000000000, 72547416785893428836489393558585627512798799882040443006273854963860650650056097902418911559680000000000000, 87170308856950497188327291873994783234751815886306039433889829933934733932166500938980614209536000000000000, 89243513311067430639886069408685342255108438506133319061239804339505012284122911770615622926336000000000000, 78860004522216681115264249378902182269916732957386057771063888118798757371157835774449130930176000000000000, 60789219080856090197014337427559040121587443408655578978239379515934615760975364619034084297932800000000000, 41245404300319429350128169765417906721713328116436267377543833720199155514898090646527108228055040000000000, 24822385067308885526571955938335407529071161129219651446712886051989918043576687437832142947614720000000000, 13339626104106476045666403103585033457076525406615482729518733744608240560722151357444464354263040000000000, 6439478879656207893467210167418472599147104678150938991896685294891384551897663523558841898762240000000000, 2807145537776470061189284162619978086389971610926289501475132154267105333123767415391072531618201600000000, 1110349492579582555602280898336478725041074633150519739997619736782282289490335248253777561308364800000000, 400237593414825195313374759790856206930333476239412006807722316620414843004332210835966052112793600000000, 131995703818036047665514832940913891788069273186204070868533735518769946726287295938948395905843200000000, 39972875091733191572703881139682603396659184709143679288495675438830547218617584195946760026193920000000, 11153006793951261739522758854555835250983056286529848575202570837877397841193259365884638426824704000000, 2875999120229553555350680476984234364398755149066401997007636145149030778673595310656320085950464000000, 687398968342255912964680202213364333600586947979837782537708488162815436282050918502463499665408000000, 152693146683733262335869374049650984042600740583807326215142651980149383927122645663964125462528000000, 31601713085773269324396290008099027086680240300697963892390346878548061997872486280716854755328000000, 6108042911894942506850280896468969567314751988783183012279888724279452616282923473403837444784128000, 1104969792501603504723380291112956486365330516681314429858852641827018488164931804301630208212992000, 187479715590965029974627719489116306708709229230766967491820465288362790337782617723880388060774400, 29892315991908957172902645679495001389292363727977997330398209904892565685580144882523950179942400, 4487078431685599291704546240810393831455604726689900023661597923589667735454664088616485456445440],
   [237085279125274740674852197890429341354268188838324674401222596726906909650919888204595200000000000000000, 3319193907753846369447930770466010778959754643736545441617116354176696735112878434864332800000000000000000, 22319618875762085035500258881716324450642759572842596906622183987928338675483450262788505600000000000000000, 96102714945936825678486282517762170357737637952596005988518677712269117893110760212948582400000000000000000, 298053739548590799359052247085818385241357215331436177634906026561669115921710950829051084800000000000000000, 710214891260941895888724997641532511001080625097794390724812966432147265782365359204605100032000000000000000, 1354514057462366440200816912389512358707830493461322134576383709905568658399921080560787400949760000000000000, 2127062516746345259624957650586884836684057225747516035297981189412724570646929562067269666734080000000000000, 2808284304527215961878583791017663877453059328667190537581352365771099712318143088991330262581248000000000000, 3167720347162047865951481113820795786864762074989906378908324499533512820691861072834129070915584000000000000, 3092198633498072678736253522277477793541576418547619991634042463621829875798379793066567602798592000000000000, 2639813232202051063066361505846833130493294616939492575710444206951486252348397999801399239717683200000000000, 1988391340394037890042135879099897512647539328056878651533167730368917402794646201353083286580101120000000000, 1331488904684221478760771704567441047684024966326332605938140027339336386651566724646880005974917120000000000, 797876994558046641892700428274173411821661915674831315499214892712120021562699065144442924795166720000000000, 430341704580849708746094676734874343379619626511604915116324522659940912713525894210274464765050880000000000, 209996656567827130083504801195401311920694980988620303832952778504962032728825995861887285380041932800000000, 93142895940296048239229610021344968268144447903851509449381571705582024765195959644782192078146764800000000, 37709784651306288318485766877540556865421014137211500307161249427857776222471763588067281163465523200000000, 13989237964816821968139624233251237381164344740136838051058014848668284870849371836882549986243379200000000, 4772007891736646219153066072219144389003470662999552880644851862282728029416508658697954588476047360000000, 1501714503576717183273083250693662527119353000684491193025898720893350635257082795229840734993514496000000, 437280363732512966638107043943576557347368413003247850522851648400033034559990354858123281544773632000000, 118149917445314081050144321623832981939993282726788835809636650961267233110977613253443634130321408000000, 29698835102232676472998798473534733886536734260913846130407434273272209997586680235926575120384000000000, 6962021251593387355905528543863241901589439278711178362713704814169533740310972640252534814513561600000, 1525497589427856948560983042208820796664540866292146061420571242779877429835439086206452845200277504000, 313110359154263820263725497786998824704481247457854515067997203881877413852880658733274308062216192000, 60320808419126233579552898833999466064537675964856513126529060067000130552758397920807652728976179200, 10928086452498634931964050512103528088015269931274048828388875786426631418827820129944269974247833600, 1865113955129141746357264281331321054837613824910047625370741448695873844391292184025520823357931520],
   [3603696242704176058257753407934525988584876470342535050898583470248985026693982300709847040000000000000000, 54055443640562640873866301119017889828773147055138025763478752053734775400409734510647705600000000000000000, 390412249443354979067353265365505192483796607372640583712999097018017501858471094329855180800000000000000000, 1810017918280265803591659209232626371779682820607641185948540164185982174283492271646887116800000000000000000, 6059564343297214301722713040874013985930986405378103814525333013404924238812924692223596953600000000000000000, 15625264013184742643652726801211442338408587783928723305521718027632334474095123108748375097344000000000000000, 32329466664715143050238962652663801061807040007438588382199362901224711927359844766812932333895680000000000000, 55213867369994024646158806376051051406648019964205637887482235015052602752243413534554220092456960000000000000, 79472976201520373959722793565449566972118854454113029536400507362857016869842283113142089221668864000000000000, 97964597391161517547039910160961063076198108285124361240480126149897167824928944304449452213534720000000000000, 104745917258931010126255015298600867306368210739622484572278570274920150513899362852342577514938368000000000000, 98165481687325763689881869815920536919097427652121971042557105728615843654784472738584740661035008000000000000, 81345337517955337113616511143887439524054962565192585926000712163982955709333720091774403011684597760000000000, 60048271033964105255640346940475309779579908871871688086361641545625392738451051462015451957076951040000000000, 39744167862479316899662049707571763476997453278777442643715442629717893894339810362320989299733954560000000000, 23720394245184685973580745062341392842821487898371223041189335029416819758796081277480387411150110720000000000, 12830455776217689100268610922903780393877708882021537037655935091973525255339674271150065562591585894400000000, 6318369670620192452212697049126992592603849753881659531237056890813661027658678167579089058641058201600000000, 2844424639725834674860598394585582907075265193875926422675250661981795786713844718369841381404101836800000000, 1174994091899721973458477183471976249664684222198005364451926443090877170127236813195046214172252569600000000, 446908649061326058582194486569502693956017917703845340263094375847710819876899129257178615126037626880000000, 157006070599451417768873662546884122742307990043103446997090260277600107447688896942478620917707571200000000, 51097430777380886916808082142629306139907557922842674443659998012416774363313122747429534568898625536000000, 15447085941105836664503695995652737514889600349253674878256353708456266789183797803864479696781574144000000, 4348690747442652357838786367600101189009065107304104796412754853968270470368887404695763947224039424000000, 1142779877649739381128128426837591872989141367165277031051915543036761641359691514038214959945608069120000, 280945174326366437331477966328948517070349784147893285009403798743170455570934110815553742608051208192000, 64749983316164119545853111820806723583454979053018855793617751595268726472159112342291424206634614784000, 14017405278006018584708099880138257073574322065260941785566372140401680892366066462105390325092161945600, 2855666877421167195304369514563977515219899351518016819025902837492700853406115181959212496339337216000, 548424445367989988131169283470965503162381928852097264922237368536503999401210449199948300293200936960],
   [50902209428196486822890766887075179588761380143588307593942491517266913502052499997526589440000000000000000, 814435350851143789166252270193202873420182082297412921503079864276270616032839999960425431040000000000000000, 6287825681177531380137876778932562341641641981831601334911573282857349126143304094182654607360000000000000000, 31229284826862580920016189412097721379054890903701674123916871646107076604975775606531518627840000000000000000, 112246185470750256123812638175269119639305527810804667073218760900737272913990604167774145085440000000000000000, 311429285531373367487008722160038381846747207426605476789907194765611379710709391823420723403161600000000000000, 694832889665803651976980238190327504889647428608916442373234233985376340114560793990041886460477440000000000000, 1282388095696595598979245697744796329157687196825675736041296183453279179742386767587812794056048640000000000000, 1998972720700878723401303415616153026598374456918707309209900248493469471234292775778499591879524352000000000000, 2674122143318545385020901184074426045877484594342248458797510491447943786613112710087538862807056384000000000000, 3109281254064189910107304785026973541633571594272056145357540243278147194367693780040379126262005760000000000000, 3175061585513680167289845856144278100826314823443740963086499827543513483580651607272770080611709747200000000000, 2872275809462651093578795373904421272053640306382891263398283029182965080185001516323172416375939399680000000000, 2318948141252452010850999966601761800548250309984447998712078422104966503020969244386833873798074204160000000000, 1681601410810612281085263104488424406216528902109741277769033110379467708975670669217744372629168455680000000000, 1101428884760605964221843321806384913622200345946789704821304660065651114830628142146963264078505574400000000000, 654862692518484826181761064030627111017336034621174053664379387753443883566605630831248914029883896627200000000, 355008081332013977730133185039080465801271662374897635079025433855187258889876379362862087983272978022400000000, 176184289376543163596498845283849900660248450045104620145257701300524896951109089409497993176311398400000000000, 80338976158094945360138069486377472964924106017535605285488135123348253418209409406292804582235963392000000000, 33773066746579921427511298998671504089030501340997964848780670936384074495635162457353586780504997232640000000, 13129219377333974943899497228045441587984188827810199581893946004620557371733391211117061920629714845696000000, 4733362253508615574310554466884954417775602992984100401074925920006618971698323942681034058571288936448000000, 1586764820378080635333733899524484684795081577614745670896212757366373542713171651088576428656579051520000000, 495836306861410598100078083013759456252438129298253605451355540042245432461259828242951790703170027520000000, 144759750909597324471477610787092738314051084222019445704690284824575024526636639627525910950111147458560000, 39571165793302615350862808631602509298779115088985089185154537949265209148654892096187824126109685907456000, 10148741866123219906534939583491931337715639576554579293334840637747927578235064284630872505097184608256000, 2446679235329978705416767205968045265147393907096519881509371167532008041273601925224328285577439661260800, 555463223015917604082334244421046596929436949753344066296302821741151872736500766649961934396327565721600, 118955859236652742708196233285989213073078160811439987550880095157879195436205417384007979609251045703680],
   [670711465406824296960443046041461189875444067774340053002536358815752272027044705849762119680000000000000000, 11402094911916013048327531782704840227882549152163780901043118099867788624459759999445956034560000000000000000, 93708161923719201725920167702347850298050477776149183586328775722338617139999011806470209536000000000000000000, 496382670422758381698614085410714937471022462969712770508031754916794571308802749459694585118720000000000000000, 1906505001553758481001918426050675533572537809205930234492531301586621402023274491592618310369280000000000000000, 5663350602905104628721722605168077465999520179134316520480838674380159148009965247171980947777126400000000000000, 13554257868435129511762552815349908531900166471404161680853301537020363167829341589087641899494277120000000000000, 26885860101940440849534279248280538626890799083875200439954825073059664817563759689951076346652262400000000000000, 45127178745625464736241812000444557565463244783028691157225331979904028860041374661232671797580660736000000000000, 65124365514155010472813769273832993905187527367138743627874839997000342304419097627064148807578025984000000000000, 81835188413910784087928872027712441938238270006286232987176104696738998930642863194202040860476964864000000000000, 90472473392826369369258246399055639553595788865725176142327625368445880259182752570809975329682305843200000000000, 88760109332623261455457163121275446483734109546697114458014366912012379883020285694124979961429061795840000000000, 77844439799856950447205228716188003009124383151391777818724737902411143703148978340812523105621010022400000000000, 61417826412749697051634769129720242148895402902739875628378726075657212378272150397960904931899856650240000000000, 43835266121867200623680736737525642800588920391722798207472899604680321194922894230356000164526895923200000000000, 28440966003786754223812132245489650722200502088662717777442712187268883424679667073279919138926495373721600000000, 16848450997519518279897314219862996950008543464828055298225267169566870326150660628609542510840362565632000000000, 9149278999100028081100353318720549219311869604660993538865124856800731031562736511297394709385502837964800000000, 4570714575778148483382380029325842570036648681148589360160546793323360235880940115085744965603624484864000000000, 2107545895700165535396082928880604577252521507138837162222772382583656018902361299448972086077858271723520000000, 899655186087002693521893338773194921567288512436696243695171981544375453747884526531204337135472917610496000000, 356526482269849210398713426119000871573434461356676834258183318229056158595370932837975258202715291910144000000, 131506495443518655027597500802103257352904092916241677680615376985124509597171800196704752545022145986560000000, 45257237263795784298733369426259051201493482683627042983140757109142669764413508972142568786173406216192000000, 14564352696024599236739735435667921908011096489941024511930857448272213854167975731728706943552720365158400000, 4392096383042541183232912730965054062105688594752659426847843867667721895103037456768297394691407114928128000, 1243625675343252328333207097779185180755763044846337347733242968715736788739107489078703681936038371000320000, 331248470715306466560527843921384625279062691513604959692461291546086148181259917330229522730257685571174400, 83143413171584072090167103473412969332372561459915782093440739382228689537610607337462024197277660846489600, 19698494552740165597997662936670097799086393293040511288923679990398342310678649607153717984053604636426240],
   [8272108073350832995845464234511354675130476835883527320364615092060944688333551372147066142720000000000000000, 148897945320314993925218356221204384152348583045903491766563071657097004390003924698647190568960000000000000000, 1297874216295974002167060790054120104383069932533977680201459215152806172123892477491357794959360000000000000000, 7303945755222590620646669113395002109058512995816025351152806913097213335204496981630578023464960000000000000000, 29854072154904186225449457887708276782163973553588987451577044727677650418962780403790457853706240000000000000000, 94537518120279680629836678521187815659351904681691647364346782049115487695880707939147924111779430400000000000000, 241607536740121456414396557152950347310557483467864410981975124880958555181631046912257402685945282560000000000000, 512621600397915623438329284175845563464002503880735597987710991016089674124034531116780077545936650240000000000000, 921883326405961979524179444784297559030340309693719324696151888553729709513054579009968008037713051648000000000000, 1427782403039655529702865237322808867130942638955950633229366813311385341567497273390516961848462409728000000000000, 1928598514364385058044039527524914653386544204008313442486021349237473803399035843495176624516586536960000000000000, 2295555806301441108774413733417049015404150647448297411630812830100790119444612313790171912335100634726400000000000, 2428437506450901365791226106872270378608786905281489748053900790170460642126958321350415727228237874462720000000000, 2299969639847828527225056156637505760668943848615821359080744161402463016820405382018858082504195975413760000000000, 1962456384670609759222703135517239057146980385548568131739104983813709233622678605778071893303584589086720000000000, 1516849938301749719388384282411766824994986282947215305440812698611470430053039094392888398166295052288000000000000, 1067222020286345739762571047910484402203182242092206768130338823524577550719568936417380102498000965520588800000000, 686459736335894987990115280654522027627337466198236146769002755382057928668288310782074748260221544982118400000000, 405242192449939507053643166776094370189314052265469295696696865178620923346841687203106775623334653381836800000000, 220337022239013655496657061616136470711967941940344950150514339707031522393232189393393409448202374584729600000000, 110696530701687471215588920342418181686707652716122687929121714843837771439602804539742293242913536459407360000000, 51539505120391635248024762036745592207457953110134239768995053654226405184648790694904785778725576341716992000000, 22299388956749529492365675039410026119883792411103264620711500331629103088571763368691974595600387409969152000000, 8988603611791395711730077075232987504791088095307732649621501294701652162733190862824370192002002991448064000000, 3383464873248275575168199044987172012589506750042031567672908304612829589190686703292308853238857438593024000000, 1191947299492764050602260326595150830499933412191445493869039660156212162814082049984486465904730980661329920000, 393797966600961014754381445276780450079514214149910741616631524988701807669015605545957320369630648230477824000, 122250727404993966740070996242183772253481816734706354972161253571163846990704049485840070533228536273043456000, 35725819481122822577789318311484506740881810771967757868800772459039493752693340203490097224008875270943539200, 9844917431671079843753230611543224360330551138229530223538154776668135404181002782555932334347438381019955200, 2562397705373754955836942967432767179221610502741736981900200365525241109501997999647373289663502448559390720],
   [95782304007220171530842217452236738343616047573388211077906069487021464812283226414334450073600000000000000000, 1819863776137183259086002131592498028528704903894376010480215320253407831433381301872354551398400000000000000000, 16769256567122352038940110192882841085714306407735382096570645500209059171141058807213566250188800000000000000000, 99913785282583225513218827876895127436355806349831849686493728729686822654401678469877862708019200000000000000000, 433029300589397425450574085494896984256619308768712135765550679817964936274512322467127311623782400000000000000000, 1456210328559074131585804859792326735377982135793375399911328542569826117249489820690343431289962496000000000000000, 3958182155598822771603333946353761196697112008282946518133153082940147927168887585284314146396627271680000000000000, 8945469550216119575017244808029289145875524381263728607809398243895109470173056186684328267243103191040000000000000, 17161396593947465926982501385310192392310060929649384647236182205123170018245484566159471944569574129664000000000000, 28395542488968766400450358099351699869531936621555117911496865631209163176816527959309397129985106378752000000000000, 41036640415682501341573524754142140413851934345327541509683444232672369004984677055097506768006882000896000000000000, 52333188181724104092438779468285038061584082555455811712327760061622968652959491522523210841674544159129600000000000, 59398908130488510039009998681081459886584591205556427384172146324618973353668861086933901055444016861020160000000000, 60439693707834935332877466791390228904955435584237997456745851984792810650550789252714743308966938867138560000000000, 55477565205050299555994881136411814651507363923739124083168504802426748246123515397617873496967721475112960000000000, 46187754165759823458827383014807540810726331694144252921297169193669208740863478525085940336008006090096640000000000, 35045768987845395066406909189739477477318992674583413032457769941085364724637142816275837775537034148341350400000000, 24338942409412644122762830897470209596150036418065365288449245670473174106776117755028082322450444664071782400000000, 15530857726439372895256174398693484081558903342026528579117872869819900154967847224213682471033320572033433600000000, 9137548527615926148391225966047758586604741713644264282977256749146861120110157384263471523343163603917209600000000, 4972604907970390886326635683671758004942102275502033375216410587631100279797372586277160256615935608598036480000000, 2510287340530508573982493775298408243373282061140052727168414949208296310316991558471541457054078002201100288000000, 1178730570166190267169956246085253214226505263552383029243682652781903932590731264145927024357620344397234176000000, 516104306904448694995398101333658289370731329195790679558579435108378383022066633707852636295491368070938624000000, 211201315491635672963529777728988089933667426026307015437213667304077470143543961474680278863332111118499840000000, 80952292052493046880698519514263319751368770335120728315362713332562749575383521789841629498188278933120614400000, 29121406655242242929912040044368384820114130757051478906585675576545032372323865620791284192682360124076982272000, 9850759390948975436286693556562564350164215427059729195914256556178093252208099859603415775238825104948330496000, 3138890736598176832731995482873445228109747209429173593912132952693793926128048416815085536684633342382545305600, 943762572525966158150380141888452444666409891740331004608423221678119607244599364559808522325551228230880460800, 268176177863968141923302696668535307016052041961020061150908551218239094420668429881684136358237520444899983360],
   [1044027113678699869686180170229380447945414918549931500749176157408533966453887167916245505802240000000000000000, 20880542273573997393723603404587608958908298370998630014983523148170679329077743358324910116044800000000000000000, 202804322003571069174472951177628469691443984571864646641591935458807346082026743562943123056230400000000000000000, 1275375484065874937922501879341976668291534507850304773286141456750995456413152733874099103098470400000000000000000, 5842124410033150430525267109368034710644206317509612757673649255263459308819460879787617975848140800000000000000000, 20792709437749817816355301054566363681306140196772568166200485795461108422623999882283243177301245952000000000000000, 59897383378235254718208374264933236059949296623665954149850434015163654655719503122856241231131039498240000000000000, 143657736728329949798088326739938158889003424356373749733910734005970454835513234157052148253731145646080000000000000, 292870834427643069509946607372994005746333958900382590458745230813063694125316410265989491315050285105152000000000000, 515642001271490243628916599734656766279542317527541382101412105713693276731687958239519882514061464698880000000000000, 793986060078050537292383121099803110648082123725401513936031400368901350687043527988619873823585745240064000000000000, 1080237380662951181910709342343132084694758766222710072492307872719131975858067232144477422379353547735040000000000000, 1309686667181021196291146631164044625380216206467913879978727313019206081627821621957515629007009008509255680000000000, 1425249089999334023718696686065223081485943387862738113314829014775998190973986514922947333787950837053521920000000000, 1400823856069829289663132481055769003088987804978963742157972726318441509701690843811649540288173175818158080000000000, 1250238976263104336582486740411612111392633769486250372566369446923722750678121650035367271004653070172815360000000000, 1018093899692573445026491275676083914185161688140294187114498956874925242563465057388503205763396119265751859200000000, 759641970978740959723724985690794319812781091776724205866442082919158564813174043442386803523530471366249676800000000, 521325759680025418350143235657725661579476365374762842786772764917341184616092168922459612010844581842544230400000000, 330205054297745889546156730045388557545873686760098430444267105986166295077719789863367026493229642438986956800000000, 193639636025249309635838958958098484327093195529377898363339082318602642660404248072131280833608673488892067840000000, 105435857168176822191208402025728429811937678017511635814471555556924916029771196039319672614877483989918023680000000, 53445957519031841125863526038125135112308658672504871596268495072218335892130021303076190234851483520438632448000000, 25283481456685205175990873572287504128126974091871133129966174621567922381550583085690243779051901375177818112000000, 11187730388009380216162829100992339068287780166383363279808806377955675898654988819180731358353094513264689152000000, 4640354312609759770344845101779624169777795034234304111526236132686031295093962298742771625261516570332453928960000, 1807697992773709178201261092729096339025103192278566308947882927367209609838738238042995005177201557908599341056000, 662635271732763222362665670994044861192835896374315344425397172588248419856283531343893812432478899716260626432000, 228958937508210772110160461861817811431948394285655393481350460382585453093337195745396193579063571079758662860800, 74695094217113948406334968196871386997234859824282158349551561944944486632392270433751630697771330411467636736000, 23043877728482331099710535242769814246843048772800428611249429047154931402299495169823376806132095473782389473280],
   [10738564597838055802486424608073627464581410590799295436277240476202063654954268012852810916823040000000000000000, 225509856554599171852214916769546176756209622406785204161822050000243336754039628269909029253283840000000000000000, 2302597688875405323617005459219755942587518329574793019660179081400122416817329826448854595938549760000000000000000, 15241496991331370581044920119467881767477267452111433854425228828614434112063762776202926378492887040000000000000000, 73577154209217356889739128728088051070817056227195247902868092524503651705911946157027029500863447040000000000000000, 276312543169754452903527104893422719721887949766221639767986104607524179734703635109285644234846214553600000000000000, 840908213458900464135551707202067684618199507811948988377074221191018799243780025032977945052964422942720000000000000, 2133302643693818079082535357786804361892280563819019907893781352369629377110184529382737027487270824837120000000000000, 4605849452248676985526014155141901058770848449589134513045908444429033955646652497044029640243644450471936000000000000, 8598326224142567724549457776633097193955368608772154324448204424491269461711580329104482050560016171139072000000000000, 14054819663228698042488338526248415436512018193565793059597392961540541207203782418382386991668396669534208000000000000, 20322848567281920249931870519525932632430416593616981204870655485971797344366914006938377233362928266746265600000000000, 26216947692606922844219953317948791929757152507904762659895927766492516215722949885098719086034959387055882240000000000, 30390661934479893091973022751030300612892454909123904509769576993020391472529059392159067588679326736297492480000000000, 31852301954235213023554000990015562173875053910742080137271625719138261692128281850009319474355806732015370240000000000, 30347191491613172207142858664206689601323759105297505995125265415205220390278194523484730217147608368393748480000000000, 26407545939001400634205599772586859811182460707294169623406525492987316274997239345775189498239344774080993689600000000, 21076387613662058422257515873134714297538837321662265182120150082898998186462421362954976148182974559155335987200000000, 15486775429972573805007984641378157198704977189604982798689408975169295822955046208556182549032980066372419584000000000, 10512420361628208925286128190331752155303915719528202302611078817909732002955885429762717796217311411178569728000000000, 6612534073244410355725724238286552342854098609611197723053623272191156287091592872784376720842766786027554078720000000, 3865351598841242765226388872878501458722421860407532560163831182947209731498691107709493717647045806681298567168000000, 2105231416435513866270940947789670889143130242837387185736154585257665604920609529789544735958094399206498238464000000, 1070899258408578863985587622029852632589664361353808570098535761469340835624806746428093353648853952913284792320000000, 509927428996074722241851863866827112941271816187249109463940955266696093051537887633484362500479289833637806080000000, 227764376053764755838412369907837950822612093927634245543643462982869077542509612051005206458191772351440355328000000, 95615565271361751976349398780592123704609271682532312893382041577741476852912931081127448014907130487113701654528000, 37794770785935583935984844190255462352589742112739912826537007452753653788776081804337705146642608096469789442048000, 14091027117166027434768251937147566799290170869161108893382700645307065182818290689487462179597003309176643282534400, 4963248244109647494850278302172310921714337579787231289773420824714439555470915676301939351014735300967669746892800, 1654121419907770676903326320137882886596603273426683730955204935880732829700561345275035131279654283550879949783040],
   [104456946542606542806004312096716194428200993928684055607424066450329164643646061579568251645460480000000000000000, 2298052823937343941732094866127756277420421866431049223363329461907241622160213354750501536200130560000000000000000, 24609069610667620163430307227824791632218690853119897195071874552707469339668426476068362907339980800000000000000000, 171029012704334295492023081261613049426986532362050422777449679795801763631391696618728052212073758720000000000000000, 867829591313640596382589410254171996351245384080867590309120004906544065221008164681672556941284474880000000000000000, 3429464020987075436328958164702258558254510038130527862096993213340348931772006131202023134717853197926400000000000000, 10994933247306827505028365516543082171751102667676563821662646244852620423437613014676824010992100164239360000000000000, 29416903333374518357228659967493642098875376307179702841028755344841494538428438771683903819905252930355200000000000000, 67055353685290583375616612691439456905387029242518841631077306064460093306885640796035042927378414853685248000000000000, 132309479837659039894366388525675119768063827677580650699643850179479772054032079600571346562516708325588992000000000000, 228835715313744874364439632302208229346019574753617006355730852183964875457868326132113919855789316413325312000000000000, 350481941429747346159561013835227248459458142441405968789167471489483846657913949358786591346053440134027673600000000000, 479400584202218428432776405644612317069060036268153536410090739291715417155685051568841953090582722299161477120000000000, 589841829454976614599144089341587702479880780772859495354972124693611689461249879373060196805547630220279808000000000000, 656823534080145245095448795672061289079105727767191935873820292240377231060139090192773502572035713605639864320000000000, 665520542248506340741665431315797479370393870258635873150719460359339938273387682460707129058788791453734666240000000000, 616477384249864197846228209657640129755709028233268566060229312585524977762788482145144794505282163909401038028800000000, 524240327966258871348330149542873635221366258667296104363249250060572523370664344394730477848914202710610280448000000000, 410796680248621110299982043059363377755439430685405312652081663833530915346456773163517133983198917943726859878400000000, 297628210935724373086678482017476096968045565984772576700884742212007226706888744766397824375578581256519024640000000000, 199988763521929367349773593757650266972096490991430476006819420456520299472667103277842281191655210794381748469760000000, 124980086232728990509710990053585516796657748062077997011919535690124927625611495784578786629598242616744815362048000000, 72828382939738055067352292208412280481023669224356705593528943988002910394081657991941234197878101940077636616192000000, 39666185498917092425608516300373031695025723676959078304920790197933867374454525907968026926052670536635216035840000000, 20237668200205733007621087653783706996133739405115220001332117108088004637590272900886842992862479745975284924416000000, 9692035189591149006687078354631469782877470304623077186271496205880720473431080598998961756041243821037577337569280000, 4365354180592558217053855379423489474089918028584128826352623429407003682091340577224673001028053175700705964457984000, 1852495075738032553305994121946123187778262637868830445862596548803822434608418174156156315427309020344191245352960000, 741931305325665889243854163720656497704498464601675504928314503831871818713999474197290077818142920316639352402739200, 280887783985239932246200587909216490709456860848281208232240153903142293877713607180372318571996364242174224420044800, 100674486138742738228475473540687639772594220011098681311229186868157205803779038720311559532493549754683097633259520],
   [962820550740547264124909311500166661686026552733957382120604438585642734976215871950803015166853120000000000000000, 22144872667032587074872914164503833218778610712881019788773902087469782904452965054868469348837621760000000000000000, 248170787585465587041833662083701422272650848008723711924192568078672193061123484364894086619946024960000000000000000, 1806788148811278403057440628180746149191016801923418234634068760713602516950869684060021985080676188160000000000000000, 9613800565826663650540758006299408935574964830347000753467015289695418636117827673533706704562201559040000000000000000, 39879692513425816994810141824166852605134398218151404504728139938076563621416520348474363367859255928422400000000000000, 134345797454266226853412175328534608896930427775385336819193956190602572610252195175966412562052991449825280000000000000, 378071260107134155941314299077539271025057663982603516407034546044851397626093260596569687091598261873541120000000000000, 907385446741858388775329858900330373504829083313659622343647840757508104839821651517394824605925358451032064000000000000, 1886963143612225682855401701893381339705899168980324572241636727513821432606982104096981340054683727423340544000000000000, 3443006356542408666342868282966747106174798891652846179626835852984675638085035888277721122088054378052190208000000000000, 5568557121451743910801091087467306506906041541457221927979801759235452891943779351066741236496181814073963315200000000000, 8051061186692691655549135145985582620767610689888353307454334176606663934261961379985889938180124916036099112960000000000, 10480316561673912442854851913852428382471357084492163173722286201099930914576813800070248640115534921176532910080000000000, 12358619910758670267804377886928423408635988525385934810281425867496909552057415340497586100241548030132575272960000000000, 13272542254704894208610343472134024690342787052074103526381424442074347384765089401024890361464350336608024657920000000000, 13042484252695137464059537565992601676901907043595544136015508411241730692601470820622083845719351258143091222118400000000, 11775869399620068247811125827897249698714267352635747937280656641917564863469725841129126130043626683379574059827200000000, 9805439580385465921865788083018568507375005832041948188178159452908691350624026937336931544226466808425987073638400000000, 7555080546822704585139264743606217729275885576150378093324884847512326467087419855564732545724321369825045433548800000000, 5402958281427632802045673504869961531605650545334638904520877411045033364442102155246240268053189788457592611143680000000, 3596274044411785732746688129824916794731474639000916935167368300147914049056200968268924350440931974299574826172416000000, 2233635171230765265108407496859558922500352202452576613031221544800878126769781838705584906556945399881385153396736000000, 1297579843079445362735427516908696901942549955025655500216163663564690777084905503567784931809395040980720064397312000000, 706590127373241213607801197908906584042957583009126936225839972152681283539262504984357323032259887250745476513792000000, 361406479215831184193990918870374274977837880259640731006566895777898140680007130202520502440078277374024857828720640000, 173957824899436148323657177364020389940423609879888093856275971209593230502350996378245461596627593585223023053504512000, 78937659572359179932439869575736561169244081416222823856359766886564673459068062252278191484400647447804530684592128000, 33825366908965561121002790037268428758708800086575059028277030144838894838052897366998322563765519179684640871520665600, 13708890379481004260530203396214406594645836612432822051121546495428364795357128708780036328765918805782461582776729600, 5262703132931791278698197709991141745628640335433174043943051064801396514720886197740561525265483073783975930662748160],
   [8424679818979788561092956475626458289752732336422127093555288837624373931041888879569526382709964800000000000000000, 202192315655514925466230955415034998954065576074131050245326932102984974345005333109668633185039155200000000000000000, 2366605332456086115791750513578342723978098258536974851887232161977064286329530926515924592358745702400000000000000000, 18012275021266099536897201053526267483376004565330113788434094080887438344449538966368240512190224793600000000000000000, 100287378035601821004268225310733655411152421554875817042008250617432706224786523435257934811277505331200000000000000000, 435709277596961520650220082569798575676953949829003432586869254200181263591600867407307997793683492569088000000000000000, 1538743865241026863025663171276640931194331605381543529726928649992781325455975735595583463139741928773386240000000000000, 4543756192398360629239568291374171740269005986019186066123939998520102112059922010447102946425593476436459520000000000000, 11453326982934558597027699651564455669240168520930068142215383440730679450105201317468013012773171130586365952000000000000, 25037891793993574545479576922963590100174573225487327014152356502909980551694917330635803274879584532541997056000000000000, 48068256601130666729317060942197194173959969912263491961229810825824022609751851208149170404344392545518747648000000000000, 81872117012204791055623142689202730922277131946906193547490514805229591769723574343970106350983926805282213068800000000000, 124767057874930146619446377078177992739152334375966808230957163660126590085254285397015979964274716584184779898880000000000, 171336027939207670708454671580720691738978129937870778941337086438001272537429953323089814447553051722746460897280000000000, 213323385309361735095872409632137609520992737779345841485405742612506085394686384903542088210060390292310489825280000000000, 242089314776709272121419676982087945661761874041215636944112022726765013503748131085741758562180199588023941201920000000000, 251585294670542763934915906065464959650939047764289213717519629357431538732738112547521355184995353371176271557427200000000, 240415756040786562416323263248770404396550308770126796562403581054580585040968643985980726354552464521910677615411200000000, 212038363752815462844227560930576552853060208995681462023196208422489170865001400964201442233180710609968475983052800000000, 173175673122024435096213005894149253931077492532685323575278416037111085449641515940198946397579769504850273684684800000000, 131369080728600016183551732258662990481844465852950606111807935213671334402996426548162639223010123834961060052336640000000, 92817890042408677892149778876639952751772454953529593423069845454362054047670576799431757474201279265212284444606464000000, 61235366805950663329028629817176159127148555304796331296959742666733775178836113327369978676470327431424820975239168000000, 37811103727010903421171913829838314029063088990083620956469280230137824346636111348748607126920396521860820235190272000000, 21898899041546270723695241621508919476188806941418559920914010118080261710149582862313091579875616714659843843031040000000, 11920232912829793139991442406775730825924442183536759792935384104907603092888512368435887090588686095079292660613120000000, 6109729974884224436753411890058042339947362572167428655023111444522023295206053009038541928143615185057289739956125696000, 2953910779788548211423162402206411843863003459899164066718983687419125769760878179988013855064962879569514129415733248000, 1349358839156532570244596939347093250761244118107898428524179169598560404107208567081731526600041121223043206129437900800, 583293205581794019886681151214114095104545316505817809219407159850911140881345398907775683897905803280634170208314982400, 238952943550916280357262691288234438530964376254587637282818910181867152468833682211418632565814113643007974308294164480],
   [70093336093911840828293397877212132970742733039032097418380003129034791106268515478018459504146907136000000000000000, 1752333402347796020707334946930303324268568325975802435459500078225869777656712886950461487603672678400000000000000000, 21383296773925172307804664047285335250277273725834644286246931072681430613570793673633682601683399475200000000000000000, 169818047443490885977869554302571396366360200515840936325782187042785290519715099635614156118557930291200000000000000000, 987412717872066707834530638423083589538771589923080094687379559677701531023991637991830267784291837542400000000000000000, 4483914795087546868703154091261793958291528000253237102172575545883694857639458440108793985482999270998016000000000000000, 16565530524741959567039030466376699675213089898368465789672383250261751509722224102493652050677325099245240320000000000000, 51215509867092543526021752567023844203805812313806882063169481022672091871254930142178440127686589959467171840000000000000, 135279638839475236569201598468460414262366811464518107242710253116489584748177402604839528592734442367783796736000000000000, 310153517623147925149623390009019282101510172519918288209268831098583654716387500390289773441804793704506982400000000000000, 624993759794925627905290162370688757939038283218057473625086291946951962615796219994071642980712985709638582272000000000000, 1118271982015000968863523650196189222099044986801870001701933737073211546735480689891987295381525704335842869248000000000000, 1791662169673177220975689663018406144207152941561956286940670694566212152830122299475913854147587927856487061258240000000000, 2588776582460276806569949667429656206334874980909414310890935362273929193557871122562756489436091231755516940124160000000000, 3394006336123569673546000455691709349782741259718316203229778494438605605051209370039417685104424975790520076861440000000000, 4058914573711749639610565221379453168634563486957801034377460320137932352085320627694062410352046031658557301063680000000000, 4448403705517981410475467551010776813036409953717579391630418817399410210029829315440276447276403037563315075783065600000000, 4486249493613491504122862737928876618662201072154163007601243713488697123142295546104651905997486973329321750849126400000000, 4178740913529064181634170651763041580299222307785215476485879502667128345690115894505009268125366221376355011081011200000000, 3606858792972259553457409656481554722328929000366259370030352131160245021622041036272303340563892071248036190643814400000000, 2893603595363344358138178944177849002297358186760675568967284102340115567749211587564084120078842919765518731832197120000000, 2163540541340745329862526537154203410325961142224272028917231323936343927643564039909394173810698048753888183116103680000000, 1511466105566199445803352649794575996037817977787595480818967330727278901166637235968184198731030541005111779880075264000000, 988882879984733062118711718784765767094732206633000682693309162616297921693125484687695987265715469971742748810674176000000, 607204940725351093404660376206473077188371782718397601269560414574295126367682789108572335652303176409864063781175296000000, 350618525390034585669355606443667630731843760990380139953969910175299474334501275945655206763410494146733834908655943680000, 190743796349097494717555525322566843138343927680055337622459783338042229835192829623145643751668947112883379230272913408000, 97934786314617262002439895889097618557160802153838537606691546101274191239057685670786430654495664919733912716481396736000, 47533857926964482480937979889807282882902648743582203694350970492134001628514363887979996206100447330708612172915041894400, 21843155841658935511348955874133631917516539110679328037989044148692430787200750475270748009315407689776499598360051712000, 9517060582469697804402136881350547483618959111370443511964730595998159813867208059516399106906009425121278627564004311040],
   [555354893667147661947247690873296130460500115616946618007164640176198729534281314941223179148240879616000000000000000, 14439227235345839210628439962705699391973003006040612068186280644581166967891314188471802657854262870016000000000000000, 183389555359156209816879320156254276529546880698767773747909217950467892277233777842559194386763196923904000000000000000, 1517041050077175099847723620508663192111333320200704306250528495228751687524175099094664774782504566521856000000000000000, 9195331582402700441166608556357360976769733141433144069033860679614916898323882488811380172391080752316416000000000000000, 43563521607974912444931499135020055989563175420164996796959425347469089681563170887194963140858721551924592640000000000000, 168038633082380533056807166540202863163291658266493735224119157308334710674261674560593957669426396202952294400000000000000, 542854482163668912648702219945976195663927944273001877043953354317020297265756879691754987881842695018035281920000000000000, 1499445049196783762752075244219315885947020176785867661244096183300989376715545066816896981440712775750163365888000000000000, 3597712796595952374039683119310833248654388958662870431055216781744860247920952228322002259742766813498956578816000000000000, 7592929255487352757879844605103842035300749551426877429764560254250127242821687962940471409472309736580948846182400000000000, 14239455556433527479181479672716714166670940005391318250699738496872615685590452969790488332565341757294934962995200000000000, 23929755782333712413058497209825887413660553828279957908938065300998549605149052841591626603489839658108505208913920000000000, 36293751738451102158537449504868591997412964671032616665457540239962889167942198902114180265277668344677525188771840000000000, 49982566973830620206763144218809089043482829968450976235099947976114389928403947859940720480682518921039024194846720000000000, 62833603715662243123738112363068741320914092235430261144042232240360686702988370629276183112548883932702544593158144000000000, 72437526521659438830662674698884959806574700250508227691249287671288211826748295169489252767154935441531109907418316800000000, 76897947864378924812270363423398805197740842014574251675973842310148654155861620074190901814837797733200973662886297600000000, 75446011461268656998883223838622081754394051639489470128613561757373298953484462427275746254668562219667953735958528000000000, 68637257234489976307842247102103768033769661190650244907911448981673735414765146561130138744738421136591446756818944000000000, 58074146299379055817982394230046429386335295078236621742411247402675721694133787119765885898663151832662187159815454720000000, 45823415588388499561361548048200715857880173751525378542563818500152473946386053174832392372002677919663267049168175104000000, 33803175675734992135478932882443346671494177658316380753328373031514815471872535048026324231749495008042795839722094592000000, 23366360830727896759795599169807503968064235467343996623111527650312037497203138233418032532254884612141620100752998400000000, 15167413482623806721029107334510798909352694267442800696268955782156170300959633708524224722899774122013734757529026560000000, 9263528316727677592870263606383830025851637228879621352682202665311304433981827709762931278801213542345249381115825750016000, 5333167291126740586689972638088840658273778764706554290212635575042300908788253728515288898491416597697103744771786014720000, 2899248684281876650347240687493121751544891797519006166910943878951381102013927855690825560513506395589256791311041691648000, 1490659663876011291446096663620999910724050295652191868366759701970187967476775882398270687293659022270933895759512417075200, 725978739370719853069405211786421532189319470418171334092997717835932957104258912716837818267428729687944196881224459878400, 335384985186192993044762906985148807620407656732480911935993513546004143166029577588920949040859945877308545673624247336960],
   [4196014752151782334712538108820459652368223095772485558276355059109057067592347712889241798008931090432000000000000000, 113292398308098123037238528938152410613942023585857110073461586595944540824993388248009528546241139441664000000000000000, 1495325847747633690875362867185653372374963126266086462682204602609858555573977693312802930910525275504640000000000000000, 12864064384354276355080702684694554744906222262103734528964736352544193565036361019615795853011172110368768000000000000000, 81149105258667137362686691138620528890036797520633772391892239496316946441394977075538510164298178244902912000000000000000, 400396878114150592346378747926387089953799850710598039672673750782846671016851996722569633553073842753277788160000000000000, 1609694867831597186291820891956110290768945077928103584471577506812952882537942418596590188919054647329596375040000000000000, 5423739107076779571715397670265057349960922530510177731514312257062022974594706939754676733529305064343538237440000000000000, 15636493567697680000089526191371152858753845020723587093907442714937403652492503735235510500919189221930270982144000000000000, 39186725452706241775370359243295735269927638592214341499661229427815755333441605407035975069072600677127674658816000000000000, 86443603559997622033932975339272333259014068532693506161166161629877833468922461493254608614320263675322258423808000000000000, 169563310208761789711241011847861824378456437208360994883181451702439985862454602941303425198364145135956099753574400000000000, 298257811254036630880419103395608415624013752022329784611529722841270846653473044776073879557284747258003424710492160000000000, 473801219964942084919458292369773503128125834367124598107608658903616642846920615164884531427382328439165979040153600000000000, 683887240271464122298788641966887204680201065576809220014875883963574159162091370654086624239505046023552876737986560000000000, 901665035285939492266843170744652683002362879614816345197045309403613679607622371313186984078393112423650096696000512000000000, 1090898440994385073966882161225451717530390030332631978338585351673833032067543864778481238764556095288711040316368486400000000, 1216122120186641841641211152952064930202916924350369166005989151125066388184448678472492912460059237809132912968204288000000000, 1253743299060430835290740961135613760160654939944285815770248458298371396714364568236646259314448062364550224313266995200000000, 1199234232991028050177161957704939931317609681802326405610289069551169927093978309333840964902152642600655948628361216000000000, 1067466023998858379967867336336533204925933588318990969623813517271125609707594125394200061657857449985221053672482406400000000, 886613996708846269128269814127030130545559873389963622771800563900336024288733906432772292061990387021350993054614421504000000, 688846745471430541809365762975891344957224698626139678760218028396289775881796924144042181870908411489724295665980276736000000, 501775584608621822726812577239359865968525914161966333979896488648133654001681912732485443852667626728282949817970196480000000, 343409202733704078848778711085648831576799810444967667132601020110162101951960889259418924112486714176654950858110271488000000, 221248683606178989891382068300599521897017311208872211976563133731421604230263411726774724351033207412526332345629953490944000, 134433827986273925412982922420715793501363244396936221922084157798249839417637919055566550459927057911110888843933527310336000, 77167880033894715708305524307361512289245829461667913821964461771163341407881883554233147521493745444995952492284682960896000, 41914036942317217220120767627220014387505357869975763579073265237255986796624523573492425139708777925323667350085537733017600, 21573993809246995655852141420789881650303119111029154170569094579141200850739227493221278981201824968285965155772001576550400, 10538175456100824266437322919963498665091041049648909316404892433182594276144563471237207512931122973067113995667838095851520],
   [30271249283380715414711882070776173206370752333787217241850847212143911701916222785843815828493002866688000000000000000, 847594979934660031611932697981732849778381065346042082771823721940029527653654238003626843197804080267264000000000000000, 11609381634616859251881550615269482615665306009208190574658168222950246955539618480372510974351025178148864000000000000000, 103712107352319932371987474430734202016014714818168638330972635260794969097624474557052706068205147032387584000000000000000, 679838655222710253544263187276989586020362955332238339910152437733170997614815547991470696785960832279248896000000000000000, 3488000301268766894697807881280688466999083773356417319264835316288161399628363274287452662646347582542299791360000000000000, 14591012331742533371123050963971575718313737566239232178643359099613489567498834222410467683671038767489508966400000000000000, 51190334959285758332057020923505183347641864575124890946599564315098329965257200839222168735404467585492000440320000000000000, 153767868966551418309943884633634550518388584541420286960504424290030952449152744695895713134356128807582917722112000000000000, 401781484516834045513610865194731100263455549736734984052355956313486124485747738767218469778694376471210997317632000000000000, 924684676932814654205111844230412641214159763007317722541721365898305665133501902882867095442634196177366471304806400000000000, 1893584373719513189955055425315029773063466507187521000117999963552999670233912053803817844781770300851474220974080000000000000, 3479487246157815269464784054116493578317252185791547443780712670308768644034260377624282275685802605268488964622254080000000000, 5777833844326305541063080599152236612915890192024382129812184652533998904586365458514650851892002807794234083550167040000000000, 8723070465858767025760942238688392783973096903566803509271518693900584653039409180792475352247061702116684412412231680000000000, 12036828526290538455542625878392056610969803819823269801893245206592632368471953855817821119397710909008339123218415616000000000, 15250854747415049436940432590191752357370337427617148347108594717811480005428602080967226144398252890436816809028170547200000000, 17815005033738304107565738121868600674326980186142768501447434261134834082695609619701416130878596236021427467267447193600000000, 19256030127142453328300519373937712556171534118633524207542992599688370337704073647953472239305861147032118396458316595200000000, 19322192060685943708149192479224590312117575354723249124725914889149787298348527812260070392743362126915726911344109158400000000, 18052602011613530679938190329842101363993310614752295519631113692376995092041083934139283438834314551150466853113744588800000000, 15746605829449180614129236223918468637960697624308613463980940369124027737640922853582729661078353168709403287861485109248000000, 12854906408928416581216064945013516226446663167828695271204827814956631632672488859073590820051914479130600034888935538688000000, 9843988118949123822121802810806833569365204683317813712851547148005652124535754696583921167411691551783310493515488690176000000, 7086047008973106457412085008353906805021510813787713147891684440976082677202358885734092234844100924248055334091060412416000000, 4804106561891271276591976535365161469711601954399733020790246176396218799269460749885220106485778931598857928790344680341504000, 3073149300434262911529188825668942130768658791475903841518266246071258808951937925543513182375889447060645269904530446745600000, 1858027881338762076661605110850307989956790744979579297089164417358780523779568621987837977224592084232180784192142220197888000, 1063426002350250127254270856592640044240940399985911105909596318955312333244867512604476516252269449230734769621471953997004800, 577027181202061172998389133319057873238427600266217608689985125800748806450350548623870425427990877217488433023754655550668800, 297255055187529668015730681060812725290478716650081027334073138657352715232649975086932610059109061926881872261954108905226240],
   [208767236437108382170426772901904642802556912646808394771385153187199391047698088178233212610296571494400000000000000000, 6054249856676143082942376414155234641274150466757443448370169442428782340383244557168763165698600573337600000000000000000, 85939361646637141281687945516679915350842320897220324224797818601090451686030662405007777928843717980979200000000000000000, 796151070774115087904752387108260253413801128451234576095154274724606131953402998327019389080519536594124800000000000000000, 5415357909376670424816573571819419254880824002120548243959281783401028040053803060888183816161726077442457600000000000000000, 28848639763826762550165856945744687589485282384316122969270752417513997481744109841529834128355684383450988544000000000000000, 125381506175838166838593207104567434166322229514545070133561733577764378350756044609975099693316881759408456990720000000000000, 457305061806341225783448002017441545094962553980492895786392713859895046979453850004792471022750659336838536232960000000000000, 1428969454251440726758327976664985023509240016670508438957345550730194987065598864921295008782542178222283272749056000000000000, 3886458736964495436911541510036060173196664524450247385610424046892038451215822210672583723147600071547982423523328000000000000, 9316006745593457779184502915804048154013066295935627645005543780594364653648650741048389877455992930908175129903104000000000000, 19881781398343597454012806077920645542497500924743667362566223702866928657254468096357180548630066790421284220462694400000000000, 38096038002870237944222912747061739197009181519983676668354917170116464336135835312832683205567097378931669199371632640000000000, 66005408723126836905392150542107775435360949978902998096869763302680608048346435724688488913547331133021953616972349440000000000, 104036557746921972985779987025674098386372991381215523020700503991071899434197452849668030605197266927516145336283299840000000000, 149961197415757354906562754475612425677544479040800149243198050749576982367915591962541530765584662889610182357113896960000000000, 198588910856124748631070241941163539306442757581189423439797000962305413820428282364695056220852476069277161508140849561600000000, 242593905854152963496923389586305221836576058926368494037834627377961200466518274255364865553474390675739358066762160537600000000, 274364648611269818521078156227545224666417126288018621890817939446420874128218243083817161793203459855895904711399073382400000000, 288213679071114913530684490661611879079889763295766906540227895009610657935413387168958087066781090520395768361659033190400000000, 282045392898780910964788072542775544627043005372743108465268668464792080482150934035903440787054396401030722540011436113920000000, 257813784459899440886026021520144434305500458693637344945678522330245810657986316139827971244161691281939238619024963141632000000, 220669199312123725320720956942952582624366590763579927416725598851959489329999404279329106432740297613148637478247731298304000000, 177257973418147546384410459959275535132695664611280211008886635360858803629667332602479189557886591632019074326763128487936000000, 133907070233838400465301983972357921768506143103747006230337019687306448521562238115865094665526442408869006013938039521280000000, 95317880858419718219907028233467892125342778915903508156244467345533772420136224370133056122789944757172074392387250972262400000, 64047146928855792904196807462205700921884312307788544451340014415338479895299121119635023352339699453290820330854832131801088000, 40692045549854911760166221991454497456589642631587567477368770871526061090524908444148479530360908326503990505513417393045504000, 24484275090012260537865973297835058733936527426679916499845192068493044767026021893913243944491736339336762571061952671802982400, 13972536115701521836621345005527902435356260806234042122739692070046899578963039477727363355247388382089227441363362419782451200, 7573182368477539424265576460915218572570584815321174162780593864235414824927445958633990744723492502190901906720093304719933440],
   [1377863760484915322324816701152570642496875623468935405491142011035515980914807381976339203227957371863040000000000000000, 41335912814547459669744501034577119274906268704068062164734260331065479427444221459290176096838721155891200000000000000000, 607344986708232753887742038822999248558859034659771685034599447069040823713471789315239910210244517140889600000000000000000, 5827314939159484135104646045236701257430224585617937995496316976540599266895710569222452524223981185243545600000000000000000, 41075577330982873219167714145005020275821732168946145025478033709277876600464027406611601981065221878526771200000000000000000, 226891940938114995804799015176599996956741417600612567902712045507876132710872947316491952064240028152955404288000000000000000, 1023098945297102519980802174924948196221002339908891175464696716452506743707017322949727601555380545748097522728960000000000000, 3873761593652247611779065104193893370186049589392510213803921801543011254242531413532559361422036847175194608926720000000000000, 12573134312027037210021459836244725857262260180303265996225402220939063539469125897250966851987597456536242443255808000000000000, 35540024039598683615448709670711622274202514354205110487975868414161219057019375376602917841405658768894971483258880000000000000, 88589806608577897585241668044960510197945448762627094082771335637931208499267672556651051046592112565746106185547776000000000000, 196718131727392444908053314219241881924315305288180242338974091344090369584106247085934920283044011411686064209788928000000000000, 392415464770900834807603735485545184721973047909226534430715240758142506568570362506795957924574312277348380744320286720000000000, 708209934006015300420046555611618820028402418633787544212831737878857308326878165101730749870459273485393614047836897280000000000, 1163376384744355057483010801409596014947717709112431940932031478001140500935367748444836291253094208668596585462308536320000000000, 1748625799368769734384410776444796484851304435484193368501955672706236432613371668185562425232033049155094419589447024640000000000, 2415932046328373636520917108603227308535181376448276634200766325850261188956495713006386870106729539766377675308502142156800000000, 3080670480788947269967814351221374837005194912525862866963749960400754184222038225649318456407117713372166759481827603251200000000, 3638720859583888942871677878728206437204801187261138985632042174406062726264377385489476188127270463197686316215698037145600000000, 3993976631855267497849927562634894345565486366992822013002677131376844182604960664620970372441134423638295211374112092979200000000, 4085928792525076720851126190444599968064550747548515176859570162436743403583140324689582425722494750003793087133363061391360000000, 3906290836212610813906874488637143398158991366597408442036311767941842183418100619197676801761044703941323887056952607375360000000, 3498548010031996501739419279487332462949052869165418036796941374684078292438288385662728738550447930559395710376347059617792000000, 2941953222688983504702511753144579141364883460876798273981509518477116976067800998168478053750690352510895707959697665425408000000, 2327601782498831807376126780699342969183734698726557842892891265887540899852615551853641297729889496703058467616565302919168000000, 1735965934098658171209937977287429502857269428242759464681253606815533560685546698342405945808104215441865782800000083023626240000, 1222671698716532096555978745684308852416713412483391615510127548723125746714784582345131964781335399918998082062763670554804224000, 814591036063149566423023581754000552665631400680972956009001384737954425372075155496442089445401055898063334803968833448050688000, 514173151076726668888995062958293535694602433332440837396388185993029637794548973292278388711064113171019254306811094638998323200, 307933343236537797510692724017764223340931655927485093919727166759854291973647416733278442928105131113573561873305148564963328000, 175219271819381396288519494994452087715424031073320936165027740589338053027148647859560787934995465380081196562117038921870213120],
   [8711654743711077521795615271803349868689923296771333531492381747192294589009749898947176897828375641456640000000000000000, 270061297055043403175664073425903845929387622199911339476263834162961132259302246867362483832679644885155840000000000000000, 4102486278294822721075983572101771612277724961647078359721118126447974522923298108416213164836198463737692160000000000000000, 40718710617017280150685586619406504479415041382467690755455827928419677961407092294679730127429180919214243840000000000000000, 297070970344660106081941925601384940761555854867802660127681034775353321241090431207182529961012428955860336640000000000000000, 1699353154231568196400703921300075221260212106887746665133330065665031478523828376750750713682544714764594551193600000000000000, 7939748818850852013709498901283348944198065674916804953504622621672469078395210872730525171921545442175601428398080000000000000, 31166084223135424725503295288235714674998023277211776784140087629551841166850728687043669554050833809995576356372480000000000000, 104927083140540071860622658407303830180353871317134163194273109750013897231868432629457780674014836662628981139308544000000000000, 307814719876991266082663425045091895898284070607700700262573181556815259736930233218885890165539279067472416911392768000000000000, 796735365507518802079587546596067936582639544695050728642822565263445289174577093607863659494910486029736881279729664000000000000, 1838070923242506524864903665825693268912761773578742079705563497224449441641462967586716522817904155027692123878483558400000000000, 3811341630907896951889507915667920698516895975504601090050997370647472124161868153234216029084298404130205143369997352960000000000, 7153708532936244719825490816976762539055466345587066561307592462784247314907600743533180346945883092864696838196528414720000000000, 12227775409707280074319497092826939540888766833544141536046687120159943557680698283893031490238930333423459323167595560960000000000, 19133714782387037033341515734453298857393117463253051427624675045900917536427746084471319778743637335309045083675442544640000000000, 27534426658502645512073224813091726116062997873981980504133019623847960196237490826573853495902215386228009200490987808358400000000, 36587730318840935962479095385309387227013860926639972927833899320959338457975001964882551687850220966305045058415514930380800000000, 45055100847211172554092752232755035059417315604007839203625168682908454936821371953437017067368119399028841379453089087488000000000, 51583145521549894495876774043887818010798009018522936855104471515909599290573594929056042763847232813969809716548403724288000000000, 55067846498657614477071503499765483283837421709304647807622272415283394294126599798557317679975529318013138359523888259399680000000, 54963014463061703822121397199817643928732645911116197128847845904212055845123701130488684538743963015120017495221843726958592000000, 51414051386385872849379646218897283297992170965863263137477160993798360579399563425318825865293191365235276539387381763014656000000, 45175477516304826131166730995170281151615131431772110514039953525167896923707821062098269737277782416848394294234583096360960000000, 37361925268216508509084417555850733193229832438325057117061673460071857946976440851532475537919734706536073525212438887137280000000, 29140131638532869920639649535589238041713051246773402381372199067493228879489666414952371556530825293662791780298518691085025280000, 21471465050229395889889126038685884988771807637883452000980008844098606195951935750344904564909765116285879807998403129682952192000, 14971328396276618601164220065502627213088244744625280962715831912178287410924074423599916820062743176170744374304347302282657792000, 9893775174344149339584263571080788607670419761820934306824913974207385300921690088962933574690221647453433536184105302530562457600, 6205832363215285102165341044983423188041355052814866946531048157185317404306801068658631294400593279834229896628670802473202483200, 3699733063332643342865464153828789848060251515856842385514628224159117045121538088949885961676406996368585942279002831843607183360]]

def psTable : List (List ℕ) :=
  [[1065086350430897938467371671452590640736534093614239481913507545140428800000000000000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 2130172700861795876934743342905181281473068187228478963827015090280857600000000000000, 532543175215448969233685835726295320368267046807119740956753772570214400000000000000, 59171463912827663248187315080699480040918560756346637884083752507801600000000000000, 3698216494551728953011707192543717502557410047271664867755234531737600000000000000, 147928659782069158120468287701748700102296401890866594710209381269504000000000000, 4109129438390809947790785769493019447286011163635183186394705035264000000000000, 83859784456955305056954811622306519332367574768064962987647041536000000000000, 1310309132139926641514918931598539364568243355751015046681985024000000000000, 16176655952344773352036036192574560056398066120382901810888704000000000000, 161766559523447733520360361925745600563980661203829018108887040000000000, 1336913715069815979507110429138393393090749266147347257098240000000000, 9284123021318166524354933535683287452019092126023244840960000000000, 54935639179397435055354636305818268946858533290078371840000000000, 280283873364272627833442021968460555851319047398359040000000000, 1245706103841211679259742319859824692672529099548262400000000, 4866039468129733122108368436952440205752066795110400000000, 16837506810137484851586049954852734275958708633600000000, 51967613611535447072796450477940537888761446400000000, 143954608342203454495281026254682930439782400000000, 359886520855508636238202565636707326099456000000, 816069208289135229565085182849676476416000000, 1686093405556064523894804096796852224000000, 3187322127705225943090366912659456000000, 5533545360599350595642998112256000000, 8853672576958960953028796979609600, 13097148782483670048859167129600, 17965910538386378667845222400, 22915702217329564627353600, 27248159592544072089600, 30275732880604524544],
   [4260345401723591753869486685810362562946136374456957927654030180561715200000000000000, 8520690803447183507738973371620725125892272748913915855308060361123430400000000000000, 8520690803447183507738973371620725125892272748913915855308060361123430400000000000000, 3786973690420970447883988165164766722618787888406184824581360160499302400000000000000, 946743422605242611970997041291191680654696972101546206145340040124825600000000000000, 151478947616838817915359526606590668904751515536247392983254406419972096000000000000, 16830994179648757546151058511843407656083501726249710331472711824441344000000000000, 1373958708542755718053147633619870012741510344999976353589609128525824000000000000, 85872419283922232378321727101241875796344396562498522099350570532864000000000000, 4240613297971468265596134671666265471424414645061655412313608421376000000000000, 169624531918858730623845386866650618856976585802466216492544336855040000000000, 5607422542772189442110591301376879962214102009998883189836176424960000000000, 155761737299227484503071980593802221172613944722191199717671567360000000000, 3686668338443254071078626759616620619470152537803342005151989760000000000, 75238129355984776960788301216665726927962296689864122554122240000000000, 1337566744106396034858458688296279589830440830042028845406617600000000, 20899480376662438044663417004629368591100637969406700709478400000000, 289266164382871114805029993143659080845683570510819386982400000000, 3571187214603347096358394977082210874638068771738510950400000000, 39569941436048167272669196421963555397651731542808985600000000, 395699414360481672726691964219635553976517315428089856000000, 3589110334335434673257976999724585523596528938123264000000, 29662068878805245233536999997723847302450652381184000000, 224287855416296750348105860096210565613993590784000000, 1557554551502060766306290695112573372319399936000000, 9968349129613188904360260448720469582844159590400, 58984314376409401800948286678819346644048281600, 323645072024194248564874000981176113273241600, 1651250367470378819208540821332531190169600, 7853747288800850507531704263174940262400, 34905543505781557811252018947444178944],
   [8520690803447183507738973371620725125892272748913915855308060361123430400000000000000, 25562072410341550523216920114862175377676818246741747565924181083370291200000000000000, 44733626718097713415629610201008806910934431931798058240367316895898009600000000000000, 43313511584189849497673114639072019389952386473645738931149306835710771200000000000000, 24275093070237548847568846011856961686786839550291208191945359466325606400000000000000, 8735483217450747925329893325363664238440807124459454150827284382726750208000000000000, 2183772185256165601893726352482448227143466916846936293310347622760841216000000000000, 401099000983652429338873269254766657384172803823561212150952145549524992000000000000, 56404515565906951517539657130897202829704550899847757434366525100261376000000000000, 6267168007972140645674290343457042803733286524207275047962192660922368000000000000, 564045116835095229547940526422485166118101373643118885424700904869724160000000000, 41953768988706277994782802754658824866487751646715157850664559580282880000000000, 2622110561571323422162289175581658149299085579071239154641977097584640000000000, 139639023987686934005615186885505354667664919010607657874279502970880000000000, 6411995999427877299541995630246018779273697105309919979946702274560000000000, 256479839977085195035187636129538517355271248419772658499478932684800000000, 9016869374194284603008580219084157899928767968692694475769223577600000000, 280802160442036140630207566983261212797634688095741564817716019200000000, 7800060012278780436949705739350970608375040976531023025772953600000000, 194461329946008373089541897444066497862217610299740437400780800000000, 4375379923785188385877416191959288932183034656463184015130624000000, 89293467832350783365667730673699304126826417988407438344192000000, 1660415724155283161717818006331310933123710160138997334016000000, 28249038785250564187939311560015978921625550364702932992000000, 441391231019540065436418938036595286236103792493789184000000, 6356033726681376942284220219585125106737021920783053619200, 84621750799012414912067706343379110866228290822366822400, 1044712972827313764346514461946284249914915562114252800, 11992878514599265151937027712161613938725959222886400, 128342338443987379747245242401281417636889514803200, 1283423384439873797472452423286196587234386558976],
   [17041381606894367015477946743241450251784545497827831710616120722246860800000000000000, 68165526427577468061911786972965801007138181991311326842464482888987443200000000000000, 170413816068943670154779467432414502517845454978278317106161207222468608000000000000000, 257514210948625990456111195231204137138077576411620568071532490913952563200000000000000, 246153289877363079112459230735709836970221212746402013597788410432454656000000000000000, 155720358150110304816989593351575207634084557971262319986785529799731314688000000000000, 69007076136559905939219339898557971389942357077623812359038118480209510400000000000000, 22516435315598680707454983419762429768807871533859612482626514398281203712000000000000, 5628078359868263110075205994215392539692411750706153138391436392723906560000000000000, 1111668294836624462889495511907968160802967450373622843027187820446875648000000000000, 177864891679476887757551795760632505921048508340750025289752140739457843200000000000, 23519257230529736354559989980095458640554305773354395754195393468621127680000000000, 2613248934251345337554629294257950501101602125672040639727313773343539200000000000, 247408138884367662946478180832379523758100696599309488582600200741191680000000000, 20196581863213277356466609599714224074141945974600153075312178390630400000000000, 1436201360888809904960873153233729452383627746895165369295630985120972800000000, 89762584804756854540105315541147086718424311087740179948096528056320000000000, 4969554864612230500214145406624599900597160155816651407051982058291200000000, 245410116728120099114347262331333823267465822878004972618248093696000000000, 10876902679995857616422702317662432724042955800735324822295071948800000000, 435076107195085911684582312633777005391082605381694785106665799680000000, 15785074183905625884498897691268822838945077504571981248449216512000000, 521820634178342431520525335115671038279203429685989806996193280000000, 15782854719947174149380383194857328613359856579027068583411712000000, 438412631109625035717059286239063452660543554092506294517760000000, 11223363356406281294167162369453172064984530339133167009739571200, 265641736246301808026503515500271218561022110715370851532800000, 5830271303073835524248238930525450002000813701121117572300800, 118985128634159888843122915468218455252628790971281178624000, 2263688535251555460439891806080038004794412879404282675200, 40243351737805429988953776705377537461320890486745989120],
   [34082763213788734030955893486482900503569090995655663421232241444493721600000000000000, 170413816068943670154779467432414502517845454978278317106161207222468608000000000000000, 553844902224066928003033269155347133182997728679404530595023923473022976000000000000000, 1140825824239317347425051434755885975188909851382363178405134748350414848000000000000000, 1565972792452984107863277293610711739282909710416713771602276510118969344000000000000000, 1488292494628223951551056986372769461885191823855781905388051359826727403520000000000000, 1014124269675264970965278699813615094668181417401049758406530590140279029760000000000000, 513844999327778184203683048717179214459858328197520184830580345789512417280000000000000, 200219329111183787667890099318579672326651943447376870684256757392091381760000000000000, 61740381068324964636738880375234815209134842248301653660637896454250168320000000000000, 15430081532674863446668180661533938168040723932856047595121104359433804185600000000000, 3187660452128303954944964308233344259402716117450493722042922586061615923200000000000, 553389965289503488690170313066758567910267943862018096100312579769263718400000000000, 81861179665045334386866774222100104527247069051503708303996704947122995200000000000, 10441420002572522166923208705803835575269404658643223770343304496519577600000000000, 1160155498242813777523983352379757643112145664756942975399929851896922112000000000, 113296355225324790122203050759699416854383801551655081262443618512142336000000000, 9800720274337611825302103904173245310127899807923666215036444295036928000000000, 756228346895887223054510330826314117568828615392952492952425685057536000000000, 52370382405519057047258513337067572828651154334682920225287534804992000000000, 3273148861452675076251982465658343812977397573474160454132383445155840000000, 185552655751216514747130364560692290176171938236306664027788809338880000000, 9584331377349040169607843894140266116752797780499076780211002408960000000, 452945717014920125345507456363102480930652305978412299988951367680000000, 19659102297071319497947293878545863018168453707865040747478384640000000, 786364091826354702347390626765972896658053951676380344459930370048000, 29081512270932521983062508156459444968764110626287791209815998464000, 997308376908838559002252003729109338424735852932642684471345152000, 31801925283976258848507799734795934060794252019544481972977664000, 945360442447618360203956066774962412964189502227721727213568000, 26260012290200212908914869643326978560791816713646768910172160],
   [68165526427577468061911786972965801007138181991311326842464482888987443200000000000000, 408993158565464808371470721837794806042829091947867961054786897333924659200000000000000, 1635972634261859233485882887351179224171316367791471844219147589335698636800000000000000, 4271706322794854665213138650305856863113992738122176482127774261043213107200000000000000, 7679982644173728068308727998954146913470901837687742824250998405492585267200000000000000, 9877639216198825638624764010962564337941036825087620001652053333833540435968000000000000, 9358571355698457955901465366457313645827421631850078935029434901167769387008000000000000, 6706688156505250973464212906217068054754981548924244575060715963763562381312000000000000, 3730293771817456146247141665835046224983162362143900800066728015120226582528000000000000, 1649570449163509008539358953713034777711490810211057906491299212064213434368000000000000, 592511359745059293718701828722402958183173130735532498925235090958580585594880000000000, 176107976560500804523490575359630004908129808970894875688212338988596414382080000000000, 44007394759099759683910510514924088344831990321245923592257921919258585989120000000000, 9372500718671486314676164633266013173691239404199837896121407760003005153280000000000, 1721328249466874404126471170489166268928743094222460444498677384367445114880000000000, 275401748404372857578978605086480088775759352704407217704814881670316215500800000000, 38727697649977016467400915930995684173410354148550907880972735407863942348800000000, 4824174200307944712816222009958407240804036465157446902745414197576938291200000000, 536017515013895852449765329200783536163448274958177131174895261959638220800000000, 53453188618521449622658332768855200946884614411622247539333837232065740800000000, 4810783712596126467281965022386272786489798084159262057942598662364332032000000, 392716919374892719754742264526141279502022866439502921275644759739727872000000, 29210345461337264137387635088994551879781162228125629374556738712240128000000, 1987849478241333473619778980606358513783737706442554055132827512471552000000, 124240589101988608778908238500317574849540145536022841148495764652032000000, 7156257848099318692617107679942909353433329472050553264392147496547123200, 381102486959721701428198404109297710634939664490645379914404243649331200, 18819875855518481346857236741775439949005873380439753622872497376460800, 864177972065092821579081964023121385843313063081292712103157904179200, 36992160499482908609688185545371724178564869965054795147633701683200, 1479686419677491206353986693756216726331923064629603421984777043968],
   [136331052855154936123823573945931602014276363982622653684928965777974886400000000000000, 954317369986084552866765017621521214099934547878358575794502760445824204800000000000000, 4533007507433901626117133833702225766974689102422203235023888112117664972800000000000000, 14341269365624215086136663181478971578557349733394221930689610927810858188800000000000000, 31941466277711326553330490928342547719848330119004991289483018608741397299200000000000000, 52081936739030146839686538806487410642921573779249466382219418325133664714752000000000000, 63943937808748210313446189661312718108512358021540347017321079707796093534208000000000000, 60466940312718730412993805547666037783935736019022462131355831970172279717888000000000000, 44946158053689860238913714369549214740368669778045582084139035444465681563648000000000000, 26774381448643509572574894659535680707743052995371286516640217302925272154112000000000000, 13015723069640533749971977064142089057242749432754783615003834812390243072737280000000000, 5249406419131378319748649766874583985063337856068302323464525291526752326123520000000000, 1782537413760277656967035309535218148836971518330660631280962002016336892395520000000000, 516280258935414015415886281388345999133743664991914508240368553759759002501120000000000, 128999898008426322138782827397753271122412561617363052452974426978556502343680000000000, 28085514861566478227005846415232601069429201152302833371565907763528237003571200000000, 5374981726925986876596337676340615832492140687465467456198680828897519258828800000000, 911263220870918693385744000097448257059111962654488675778834844595392400588800000000, 137809417597743602645416065590490936699643162601550043016169077970779819212800000000, 18705081484562764599922199601657831239642003889940626293001298651116679987200000000, 2291350486298328345486509602627482758475557443032906154066164463997175201792000000, 254593251563740056415932336044654023953609375296644122200194477313929248768000000, 25774872218547720165302080471666944168227499571590781587375976693930917888000000, 2387461490626024373272312758022506708276823940525370839199477849818923008000000, 203099890530893638513476158155989860597825654055825983936645861974474752000000, 15923026133255363806685849751197010517741551994296400466510082656609029324800, 1154183651509386685946770182613947069061966581608668256253100859327722291200, 77578866993506016590847799442499363647255977704326693196231850285282099200, 4848678973385188127891153393245066571715783229791306982055343970399027200, 282503286983532426347984577550175869879139662361878362469963000106188800, 15380734337080593955390399761882220450982397864164670429745485370359808],
   [272662105710309872247647147891863204028552727965245307369857931555949772800000000000000, 2181296845682478977981177183134905632228421823721962458958863452447598182400000000000000, 11997132651253634378896474507241980977256320030470793524273748988461790003200000000000000, 44595402178397347994281844632980292925558846173871232494270097250039785062400000000000000, 118577720194461426664143437427639175618639486361774459227291549345554156748800000000000000, 234746319206024648768160996944127133239017804620460439916577420611405077282816000000000000, 355865923465473349391954351832458947655509645746940035396969304787533663567872000000000000, 422022430981915097529860209697774171291577038413668256815498818133481104605184000000000000, 398549022434146719122735464526014433099934602992433400802786312260308636270592000000000000, 304587057171583701815996419710097202024686249659203751508189838386084221812736000000000000, 191240678783687308983109544558145011393725460367017631254700986332070063867166720000000000, 100055214029529706554760509438739359227813212249622885293732317891551752366325760000000000, 44195038271807979439523685522213624093615447963655445879477144313374073295994880000000000, 16678253212838297857753372302167626900604415999065026327821724624532702767349760000000000, 5435248803370758418172083502351410891264162175069494496387036635876797469163520000000000, 1544312648390435372873284509370225439096294847783741407240900626497852134758809600000000, 385837185567755016967939521063105689696394922512318995494733443603001507001139200000000, 85414895751082097696399417103357166461295609416813634284766790650037145069158400000000, 16868742941507361953561394632359962871299317587987275697897714903771975463731200000000, 2990247867958748067470860135837386837260542141876994495811829854024175819161600000000, 478409725087773318783548933067631335049156487316248610871270749695018174251008000000, 69426632177020115351062268834837621129346579304918502088572219588165064720384000000, 9180199361031709517559421783393293174858621120646077861599703118215666204672000000, 1110635568976646634360370924965804968641456863404555544426089033754879197184000000, 123403179055941421077023695082152538487406513369175888387432896539842838528000000, 12636441007501267365569840015699741427291600893815450860286860984797855376998400, 1196347073192785705841838187533525361146401313814182123867496862701218221260800, 105028981230975591490008949363104393183377917500168463680321945660257048985600, 8573789009094701810230549825532718119945967018743806705402797192368671948800, 652464093943157162038006129749980997024199120448843637260655777888495206400, 46397437473464562762512070815383579606980586344661245124897618572127240192],
   [545324211420619744495294295783726408057105455930490614739715863111899545600000000000000, 4907917902785577700457648662053537672513949103374415532657442768007095910400000000000000, 30674486892409860627860304137834610453212181896090097079109017300044349440000000000000000, 131014141793803893614994454562040269535719585787300370191216736112633865830400000000000000, 405116244249896339875449488953707376110548107847112129340621729869613498368000000000000000, 944610939850429659302089088715505748865523106453705799408770030404846837825536000000000000, 1708719120751225558712208139157988649804054399286842317611977221809836067389440000000000000, 2448783565141424197661558298966102404466874433306747097664932326750029520830464000000000000, 2827140468224880713306937597164476185625677142568250715891078732177230853570560000000000000, 2667331906256205654679688834961634533215477427801866424036362161708019541344256000000000000, 2083428625495433272721532259699461211466236723892842498301529525151071044685004800000000000, 1363712317529534060912827963976722615539498039658569129597543695134449294335016960000000000, 756589365772100152623968430203157303270840971595808530751689277930074223411200000000000000, 359587975457852972765295483297689933361379117763202726207561623998552112847912960000000000, 147846618864860671211985504582005310992455052873988517573669721430611788510003200000000000, 53059662921899055943977139630452787770247130955765641619381292448487691540601241600000000, 16756812767162860881768635258980815704226648427676381856089350417545339384889344000000000, 4691189755719159332881659898708166002361940436414522061300526518139965413942886400000000, 1171987427177904572159627646676954879917543676247937636502217109673128782462976000000000, 262856765897900609937307367185438459511223104003472859125459637642847221029273600000000, 53215027435655988321792797871338094412530136317902496721974615687647758248837120000000, 9772692320517190783450604337444056536010204265774396275527375998489426829246464000000, 1635361064267442347775312319876420907144479144685207985145710330306151160217600000000, 250390969834525308934579755975074203022272894517249959644055524524594313560064000000, 35210036402234808556738642027615798546652987379518012889525708397346165882880000000, 4563127129300074553164700996965329211518463686324145545869133801882865260455526400, 546758449174230268138408957440034499103500664238581999781161957172643465527296000, 60750482823348445837922596547092183279324641916254648403040216238596206205337600, 6276488221910114774411928770597228833939496920274295503263542092542615486464000, 604511473906272249456819735750533033257938877998392099724061923373232318054400, 54405942250512667720737344862483156936936137695163333174089582715430874644480],
   [1090648422841239488990588591567452816114210911860981229479431726223799091200000000000000, 10906484228412394889905885915674528161142109118609812294794317262237990912000000000000000, 76345389598886764229341201409721697127994763830268686063560220835665936384000000000000000, 368396800604152005170154368707228506776355685784153659735274716413372137472000000000000000, 1299083454762009702442123300178121576527148997238857642224389789457680695296000000000000000, 3488814648247794265804827701754482177200187385345878356024560847254742924001280000000000000, 7343688608628070917331800313210068048721453579756168812013561480704679571619840000000000000, 12372594457453809917389315605333093545227793581769764662417289762182772209745920000000000000, 16958302665498305572315341953782978950903306630438373340439834401409750364323840000000000000, 19164847141648614053670980594431267891041409950204460614259016885521776881172480000000000000, 18068333735830912727133393483474917963752539451431327108829533467331873682646630400000000000, 14363526687776560673383635638897186713004237846371953418440173484740844175805644800000000000, 9724533275882120645685067920081753485961187696023132660682456347452262407838105600000000000, 5660018424913379834143658374083896117884125493108859796163513981020186830752972800000000000, 2857130976197531613191707262140863602572423263016441684379263149169320969791078400000000000, 1261139591335731947949461227347732677050609901860529557418786585457850888400928768000000000, 490460963203721242424655235591406197449165328284573472012780993438460398717108224000000000, 169229048213037136457982925022691701372407718534093122362975762298093284876091392000000000, 52136282280349765711813545407752967769489831586479195456651420324615170109210624000000000, 14425361442038875127086073237417305236330513585363557136880606246803764819263488000000000, 3603649137428555908510794535232072660929093908413199989173920914832319446578626560000000, 816763460865814041851059809313612060798847379831941381899044068057464258764472320000000, 168701141526854704428883468005331951521235895071579271754447357038625385233776640000000, 31884327563167294947943337256505054001097618910310953851445292647901665186283520000000, 5534779388041489413204798597426246024862935705833801640882874779059053406453760000000, 885493621855502083854227409939832044115900966781707617229548803301041595557609472000, 130983451282230041315341916940203480036503360505693769468410025236907740129918976000, 17966960827539992769108489207507319526090978526881212402299602503182718209097728000, 2291655959592801180737133313174695452841265097752322933141626702063563939250176000, 272488120565085426850251662686720991088707882553038698625147116765002546020352000, 30276196854927470164940925096072654573013177270689453643116997600466905270845440],
   [2181296845682478977981177183134905632228421823721962458958863452447598182400000000000000, 23994265302507268757792949014483961954512640060941587048547497976923580006400000000000000, 185955556094431332872895354862250705147472960472297299626243109321157745049600000000000000, 1000427561640650289040200457520567413714540909207592282218605401760063710822400000000000000, 3962844535577810736454168459543183653983927016731656454019743107713050502758400000000000000, 12050121653398428382630264338603759065736560062872043761060614195625966862073856000000000000, 28956552959083910672370632942673119929258155576885742870790986230350260601880576000000000000, 56161357039155386643336224588447602153601079369733964645233456250531707411759104000000000000, 89344678641805861513634336307141793790942278954419390610948093477255056369647616000000000000, 118108201353574836164132125313725771938626145811786616653489440352961484508102656000000000000, 131174663250298246878009240755776992099589535749933593884962229315568110272889487360000000000, 123598559157587580431749123447778951330621402208505075709320303769564215564944015360000000000, 99690223877465987815555553007163160834498684234578775998644705071236891623964016640000000000, 69406022297240594429157844997499131642219945354330628060977905510830954013010165760000000000, 42040357085533962336282496081869445704232686612541820386974487001281543397556879360000000000, 22319247533551425543808481795067202637224332697124468084851103332113766951822137753600000000, 10458135546383151977287017014709891767520451245045014671697092712923559440986773913600000000, 4353153645310760313023359374622648252457144897378094004355255723460313989723350630400000000, 1619344035771869036325180722141693967611960737008416619814857132317025950538242457600000000, 541343362494287743444866014444895041368098420943128305921154397457351699032807833600000000, 163467224712034351721140931265676767708387426920892492396111199629441757014292168704000000, 44798457093162058783211936172524943608102869381968513563201329533469132846031437824000000, 11190730007544589976908938039188104941538435341614151666913489314277747368935817216000000, 2558334162655231970837354187752391441827990747659075350062510575580855813101584384000000, 537236565372492842596160836155226270506696320127014804471042352802938770637717504000000, 103984211190487441021392793875664364447919563873474885464519573403937214294680561254400, 18609588429159893980451384009640123303765087432941536267998056158289311344588383846400, 3088504288354884101943260034602443490502016514531770798831085163088958449342060953600, 476635572294003447728272676332161915548598335989669789047530570202320140356707942400, 68573296780923634630939658249146883472881647177295034226789254501736050216822374400, 9219003250492490033948819608292269628537828683718199832130690230515308726683959296],
   [4362593691364957955962354366269811264456843647443924917917726904895196364800000000000000, 52351124296379495471548252395237735173482123769327099015012722858742356377600000000000000, 444984556519225711508160145359520748974598052039280341627608144299310029209600000000000000, 2640823381172921216009211843048659085417876021252722550312864019763225532825600000000000000, 11610316010619274773467812420099391045141146560397432181551710536227749258854400000000000000, 39438777656593377779596955440010564723759617366204535961958740335325619446349824000000000000, 106585829118739195219917015467643186962769054479745261292808068914899581566713856000000000000, 234099832811078013618711421672769448834975843979021642722881662488438141465133056000000000000, 424650719550931598823638845019733238130566351903198137661541100060977947566145536000000000000, 644391602567296850474339421373384856848451960162828033327280072158475015520518144000000000000, 826733514789002782479665989239077099397072178097392815947995694752649040416955432960000000000, 905037569562790733530127856951672277919975643104701031264870961765539111699207946240000000000, 852371305040943344394387859609049259972293437668003868730590325654822683054587248640000000000, 695898901516154330721125064626626790505460046868002029895648934573015809517881917440000000000, 496025265765163056486806926962846738176241982084851093533668934676202132264986869760000000000, 310751436065560815299266560214398019178758248610426116708871447336052024773815199334400000000, 172196582379748011463191676339194187141634631920777348436563941794022446477944134041600000000, 84904306138796362749824856153812112374194559526843195092188440324580364021803882905600000000, 37459466501636396999768408338694330134442547211356231248973716679772157915818465689600000000, 14866025537926915489392834484201357264203424286309241785737128121761202022327412326400000000, 5332727716550198261013666797639097772201276465138647147444683723588251758476440633344000000, 1736984273103551637338490520057658831818624148290981903940477609872282967239940898816000000, 515897694668541913145961312621870422755743979209401093218566282135690921805627785216000000, 140265016691009179979357237327868668443145407284604846064248008361102265664663453696000000, 35037026872486058307803694606148704144618679003816759808364843905348323223078436864000000, 8067855209793770383861695823401555742278339434395093064221042183178904582279499717017600, 1717904747896395310910960305469490821847319057459219910689249811552691286813304055398400, 339244340788482726075944833272239027309402840191743018969784159629989654340640859750400, 62298084844674198263716794271557214372250297131312246749362888771169425701323826790400, 10665534153729393045126978797520669001670561948795898103923373607787999689929496985600, 1706325604899304703769897793294530830619184536516245913924546357604244482228387577856],
   [8725187382729915911924708732539622528913687294887849835835453809790392729600000000000000, 113427435975488906855021213523015092875877934833542047865860899527275105484800000000000000, 1049203782773272388408946225087889609101870897210263942759213320627294725734400000000000000, 6808796920639764658713912289534322658465894921535676817725705663290041748684800000000000000, 32901242570272152935097880714904153945178919649624487380702155399858581248409600000000000000, 123499800167017597859365628882554216665970678493839389601213782534526268690399232000000000000, 370894175458482075763097398162858804431373088506297264880647388618453780187316224000000000000, 910453604204390011110289496597859410470305364848725188029710883036329106858835968000000000000, 1856593317470452353315580012216358384775539580198758794349929102075122400534462464000000000000, 3185348039259501112664508595171704786438496382543611561776622320010969512539062272000000000000, 4646243009902249902738835063882532272184031736633155051484717613016058812860454666240000000000, 5812909742192513450504011236070604222553367712256567281956205334766937508786229739520000000000, 6286501704973611964901155874059153110980634641619810440333214111273641447724637224960000000000, 5918414724502968317582181524494242978668639499830596498184372123318305232497693163520000000000, 4882156788405732218099970318168814312501300150868716817770962631643036066265264291840000000000, 3550450286307535788271354249846413709747904573558164650141424910483881831638907433779200000000, 2289448780957177572962978029624695244147530817688766241363100474189597808472806024806400000000, 1316231721110103539781716914842195584076124382742191715000778526938331240625358032076800000000, 678169114175720937616615994933847287652258525516871818445721887287465258444747335270400000000, 314681744092452055896235984413306854785157416378000236417070714961262616299242206003200000000, 132108541233569904736385712432088109882194774883033819728975376211099986735938651815936000000, 50395328617353751621258942085970767045444179593728069430706723789358562589561709395968000000, 17538959295674898552297597033796289392290516861251436738276856799117174253595052212224000000, 5589983186095179643086394558365065273749673659543148540885888056179004034970411859968000000, 1637345065855188359256594047483573852437489899715716736790409852248418798407333707776000000, 442201728820375035488935023460740991790623383277114994047342935362933989020738337426636800, 110454446779379462772829393286223096226626996991087848617560792696052939826604879223193600, 25590108535713763284999130043552383848228275825700536210886890505610664335277368226611200, 5513776933494505800363827019258623655117991525814187238088538135594942299221282888089600, 1107646707685445924031039624381303363471626923306706408190959911818952438526532963532800, 207943893179610072014706655748547556412686524323327500981016342891770976461831970750464],
   [17450374765459831823849417465079245057827374589775699671670907619580785459200000000000000, 244305246716437645533891844511109430809583244256859795403392706674130996428800000000000000, 2443052467164376455338918445111094308095832442568597954033927066741309964288000000000000000, 17209947379802385252054158824449264348141752984316567809527886225711005748428800000000000000, 90664391559211304009244306740789499878223115090879079627481293365733058674688000000000000000, 372716427594983342029092667174495411810759034473718759152667529172395121591713792000000000000, 1231694157628243222615432755718705822111438036506999294822690909824233135417589760000000000000, 3343215740748847704337249650212695939284611908043210440083329472561281615536324608000000000000, 7575712607817333689619984632248628833561273743120960786782417598912941088414105600000000000000, 14514740090112582706443307515387227827394535178594815678910517636327709969148280832000000000000, 23757719709930741033175691742560724783836558680060450648042015641888613426541258342400000000000, 33509512928760588569068088771701272142734685583776416173604084297770576282467298181120000000000, 41034702662467803510607029995782166122571222959999689022677600431928614430878937907200000000000, 43918789418780371203312801877975838454225621760577705514845798388055014882772380549120000000000, 41334022070291797974920051637934081803776770157925126546661959488212384733134533427200000000000, 34401608588000683102053043014249456036213079057758014253569924778868232246246480491315200000000, 25455032178876584431502071777175045410686044884110080393498620480459092368081924653056000000000, 16829851886115411751658140235125866893617144585630622309563706105688352121481362984140800000000, 9990248872869064664330626514829304609075761418049568292121522259748834909884178759680000000000, 5348527112102895781697981705362809504268628984952487670101289465839051278045936825139200000000, 2593722118451391946841316076866530186870777970425636138299590265079529738561873153884160000000, 1143962152922504030038276647703307604191632546341958612207210798650375468203982515601408000000, 460644746739651661767602896386872551223132274179892671831703819908030102826094826618880000000, 169963699129022735715841035645062945882736756375036899212005354345140108058298844971008000000, 57657590446419099856388664787600085073593393043409791523642841842987115850733851770880000000, 18040609235095957954246555533914144668491236221109664859989611831779809803899894152088780800, 5222020727050411086084132500129787015449561639392388586992915680945988874302484878721024000, 1402284537510853219596909178220927936501795930105730934095513991224421755975976612999987200, 350256121775552570939299631495764905028661679889111829291977983943591877172106415308800000, 81575323260691297369520501720499676258685720620635342717710045980878236128207245724876800, 17756665389146199206987962107392601666299094525050893065390569773628516241504834986967040],
   [34900749530919663647698834930158490115654749179551399343341815239161570918400000000000000, 523511242963794954715482523952377351734821237693270990150127228587423563776000000000000000, 5627745861860795763191437132488056531149328305202663144113867707314803310592000000000000000, 42767960154347804494950947303998383095891923890441943945320116090989241696256000000000000000, 243962601336928356127767301261925322716520696328716803800464585206809019547648000000000000000, 1090181661671210866530616919336548331890674566731068458212588845426032845982269440000000000000, 3931973381547990632431157738593828685444066877212925439800358691440425684613201920000000000000, 11696793948228019360326707688302246091889013327094255539904834676216216401645404160000000000000, 29171837669056511667826032073840679154374554564426224039587979068720816259512401920000000000000, 61779322084722656154021851930276688475590389254678308909300677095297294344954839040000000000000, 112246551160846167000167294643680228863995006209659857927002895976326768370820264755200000000000, 176468015560929732700305949100551441204663551557038163556433791733388706451502294630400000000000, 241822634151163045549621313259199768917392154319708821412183268463946051695885995212800000000000, 290706693797833439042294819817220469782186400135939905608646955922591732636009784934400000000000, 308354784366989951008914806011731844892399402299636620936074961729570221672470098739200000000000, 290128065690275217394674916823901604792394548403060078149730034571436220358413112049664000000000, 243345455233646850983023119982448724851955209175389294053009612710026128289321359245312000000000, 182801351043482741556717302599191069503826976393093520827619925472099019743875947298816000000000, 123532930058799783570508490359106624530052855576983336869178485396895312346440701837312000000000, 75416197250200403644782417991840883095939045272540383568063027227091341996829834215424000000000, 41760779290643577732808014553142552346416882391410165260559604313820228378988373113569280000000, 21054884729611352085948388380984399695335045186316414455903790599982375048558266401423360000000, 9700448322570200553670516269358005138702917471203433211273882721101184283781772943032320000000, 4098049426786253704710654402830174429335789029976032638329812953755213681432663645224960000000, 1592648498525324883089765050707921166268407649080887324392124598312035963425302385786880000000, 571152867700607584757474555855033696598950767243901513486918544550911071968049402380025856000, 189553174231401762634054836756916507842692010337167254348456959257766459529635643982348288000, 58376793507230065629537944554109447001063560560205923779923271285504484121692279557586944000, 16726126081577506639651324305405665271437231344837684183757131442874739756810114682585088000, 4469377878395723673066875569583944639956097431280374582717431869932124487218703835856896000, 1116310666005091168737623255413230276849784172691674053031713071565333432862051194864926720],
   [69801499061839327295397669860316980231309498359102798686683630478323141836800000000000000, 1116823984989429236726362717765071683700951973745644778986938087653170269388800000000000000, 12843475827378436222353171254298324362560947698074914958349788008011458097971200000000000000, 104733271481230919533005570421524500115955940649036021496108416219919523040460800000000000000, 643135500911551597404839597277436140966789871325582275366061485976052023741644800000000000000, 3104194893460574283470576097274629288176160662884205842053187951150623270006423552000000000000, 12135170062075639117237181122633041734299123794544074632751535763585006677599977472000000000000, 39268921317719390210242916773553083566399901558297220060298160858091793866626695168000000000000, 106927449159644845275912922341021895176330427612540723639942701343947951233461911552000000000000, 248157319523017778377759541633863228208910699696472875265607538877706815689984049152000000000000, 495941233113844718665208674434972477071823853508460330162414330218183432462535669841920000000000, 860773097153807740383840963491691391222345538556262908259981268757370990255615896453120000000000, 1306866530970587614666374454396109547888160831319291284638161693583522363015757383598080000000000, 1746535605754445786889994742777829377406513602225673771630762704986569556676864555089920000000000, 2066076924648515128003359001776875080102096353467438205322567785836882613376611432529920000000000, 2174377917877954429835274021699836897664493187271360262567919431402480265247126109500211200000000, 2045371885672951868202575110396401437528694140804767709117032213481724394323701807657779200000000, 1727260802216450370953692869741836416654280612308909537564711318304777564960238806551756800000000, 1314883048014631171859733209963547192733405487496529148763533764273340242571601932137267200000000, 905870973334601877890122715502581575941936492625440101171822665608355181675460617777971200000000, 566920957865098251973603381828781465792594645716395694341723411271333593204984546997567488000000, 323450775464289832735317012050739651391175243654849630518624912995430955354776974611447808000000, 168812386057959903535959523766930114578753915560233936250101354049847033308568351829655552000000, 80857754015061757485649790744428566508481654820807543884815710717673216688620882863587328000000, 35653506730367965434095727493670924649520618659733846894564751395057307237067672086642688000000, 14515114297833018904426196992293857005770605951312306248233406766344644834356191290368773324800, 5471228218017101656652410853128209784904620616514327102488405480511420799087930579805326540800, 1914432488222784128203534171743068737175241836287861516040491912149815603905596492382155571200, 623403729373752956287361881575425390175791053567335518379635505202522129737367046557846732800, 189363981977141767350134261637423264656569553508376153803883936346325585030535959286697164800, 53776518973131143106844034775031862292081630451498317160872540067241896290149029579442880512],
   [139602998123678654590795339720633960462618996718205597373367260956646283673600000000000000, 2373250968102537128043520775250777327864522944209495155347243436262986822451200000000000000, 29072324359256079818533129496822022266340406066566315653003732094221588575027200000000000000, 253212693568940141911532313826062103231323128575240858102465612185725899584307200000000000000, 1665432987093330607620388001811356689095123185340235811194017225917405625896140800000000000000, 8635152920615779765411252350020293281316643318307370676006620383404880504645746688000000000000, 36373376282213414706070575581047227033429333066317434523072684082791298039275323392000000000000, 127222830743580878407536667823113530671386377423634197931943172319173509969212342272000000000000, 375645097956606074933478734937608853375865883992995830858048698008092202126752612352000000000000, 948425604018835443965192981489262959329206482813334115591411759229264176842987798528000000000000, 2068790971332651934103649967502559581846983300239635593125988617375738908603126088990720000000000, 3931870603736659332725395239966244877270674438125163313957285616523512566932652823674880000000000, 6557731969094465263747960775894755565976048392528574137390663734509501522390987288084480000000000, 9657287059833343595651909321938313668550031488407779455677197770322323288318765464289280000000000, 12625852435917313864619311377954269281060919881642579823410725854996794006204819250872320000000000, 14726139327061416178565696352391198111038556871523115223943334283254671407171312426994892800000000, 15391386445506757183906562251315044172171944012529886463643427071276864956728733693326131200000000, 14475262378744792568441063446675237208023406754457832650737979117545001885521876811461427200000000, 12297725177536838979832589231053159473761113585563666312971683598940931516773102987195187200000000, 9472683513584964821736579086602922660466106147812026853005956698011377031896119888366796800000000, 6638881782044591985790870213132804420165807488652879557991672280255531455313569470279057408000000, 4247621558146636896417837577690615375226795456187818440943547481860345084148032260687265792000000, 2488956437435043206601742176434043009446320986932990228315417144803427490218904813003866112000000, 1339800231840777142732533019448727637313947052958345634497711853398170994655026317572964352000000, 664485397961182552463501476788894196883009305278381883436347029754141918350527548146843648000000, 304485565511017926702640419866912327472463458725203774246665056057573630840153171869922702131200, 129252831527553135746815013350247612392961954344412020577829044118590810749264835681387859148800, 50957248913441825943873370638998676023365097254167676233554832069410554730547728300779556044800, 18702973194705129319355187284433349862774688715006319370439783098088037548984556478018669772800, 6405423576805025025053161099116476511922189454142262660719583301233763537218938665128112947200, 2051449700627730760982296441138838200196933909157645401557736675757857234237977027165124820992],
   [279205996247357309181590679441267920925237993436411194746734521913292567347200000000000000, 5025707932452431565268632229942822576654283881855401505441221394439266212249600000000000000, 65334203121881610348492218989256693496505690464120219570735878127710460759244800000000000000, 605318599864270646305688593028668852565915969770139470210920443508018286008729600000000000000, 4245606378937315243415267871583920005589168928194068627318845140213526779081523200000000000000, 23535144546398039345720924933024329810701597209294621208129862663779799974505611264000000000000, 106273674539922828473488737089881572498324912345588592243360373634897008590332100608000000000000, 399575967243967635630857982102424212381125389294872582374711862919971073671127105536000000000000, 1271835213971202817610322751099319851972049166002858114618776479621348002760845426688000000000000, 3471548290805733608494162400132948547445870202310817079027082875954622970182179487744000000000000, 8210370871248839284177309386832267380447552491202219342796712242229846999344856778670080000000000, 16968000768208909028324238213431804291975988516158377049151567159466230631847850714071040000000000, 30861430402662679520466887790542182831556037083628113640381185324361365504484928986808320000000000, 49701176429317804285678279952395438762183710991483409982759728592584917462259348841431040000000000, 71252150926813912986767393568449280617356886286308163969071931189254857757140544944865280000000000, 91363638864524112404606773768900763653238512089420892278508812157574353753513618527643238400000000, 105235861018059360144430544135012683831671633811532125534584850605536932701077851738000588800000000, 109317936961202559169949980500411467826735251649105096876284581892361022617636723012245913600000000, 102792729486162635546347140770275641363819080447049216401040116912098529594453598631939276800000000, 87798968151653145048920111248127218941749844177695829462189563856092396486690651500865126400000000, 68345199024435165743281514601545147720435048116499775154787769366673274298292518225300160512000000, 48639304379796175601831111545447164052813650211766573288609904352394622572707199137125236736000000, 31742212541086095330010851483418958305390132583427342557344653133614566578931581618810257408000000, 19050757094096317514169189836553913101516083486549589131587038861879218908892523217117249536000000, 10544228138147172367063163477729665415772273444689927855762475974532005050788724933543329792000000, 5396304039234741531579410874131453412702725374144035834668951936065311187835801676534381123993600, 2560112439070279054870874938017785835415118046654232762699560262430702632517082492688946901811200, 1128641490973823705556132961637220414125891620687733715694391929656243722739987792320352642662400, 463439512385120143912329022632966706686844884050011966057843651923662744730326013526936859443200, 177635381507759159344945151474474307121239683927036216799339678198452844477796778974721448345600, 63691202327304384560584071934983854923713351620961646478589001998012021216365311526269813260288],
   [558411992494714618363181358882535841850475986872822389493469043826585134694400000000000000, 10609827857399577748900445818768180995159043750583625400375911832705117559193600000000000000, 145885133039244194047381130008062488683436851570524849255168787699695366438912000000000000000, 1432621478189426317705696309028670217151891990877416751978536317188321568201113600000000000000, 10673836801504549159798760140331061948211435550988622098754915814681940968079360000000000000000, 62997710359978639018506464967263096504887988654457999517484361761806791730029133824000000000000, 303591229015275054627728906620950461928427662355968187250966608653177091227364884480000000000000, 1221176631029517212300114038679398166825123642362903370817051304051804779905103691776000000000000, 4168811427256829249669234474706928566647079227773070845219644703594877561060311695360000000000000, 12235289274507138871871539950303114828906309529921731833462729865712107000412036399104000000000000, 31194932017993102454012419233821127248728232718131041217509941948964372332275378316902400000000000, 69679871154648282149129670974098557263010073194359375108468897644678740371754835393904640000000000, 137330795145251943671301878703998306804446901332003548615720175877255972796108517461196800000000000, 240268874045649249612619928229108657645858563194521843966417488182724308264877539605872640000000000, 375132116492996760567877459889268430161114786923880323349542381041645597067350615523328000000000000, 525113457429497534214242422466597612940760443028594433470039673717326428181446130972124774400000000, 661799216924330439527592351173322575217631930207339722095038441064306445658170694846906368000000000, 753820417481764861044555922538998163411882032511102958456901968825978808379912502239664537600000000, 778787073385167403097090472967674729910843806470400780668926096646224651993069400711233536000000000, 732185167449238329068251187460525915062906954988264782009243927218659016771613431496599142400000000, 628400536006477012293757596206942642845479443851391833926062272407640853187296391907466280960000000, 493810891656465305218785899725942443583744341464569870321940754330541453446133864950688382976000000, 356311953711651603119177909080133182438887295629431379254152560657315108716817803955740344320000000, 236717812634206218562177772931127236339349237451985628125545526924763072665693318419343998976000000, 145177575770469204461264011905435890469895130471735755078696294104845089082686131852332236800000000, 82400142125965576125993981244184238717273896593081249866989503096232657623273875060523288598937600, 43387448304518491801412152566231618510286311625098006566292563344753296856527425085400670011392000, 21242868263925216530326672343136454798984618028967386455804040103020175495338005707294243186278400, 9692558580055375956067232072497589277593729152313169807981830952703226677226569857165504282624000, 4130116504244511418824486185453656250415054042595630981905682937749917235566921337901090970009600, 1646899376199110386623740876183531740590583282448617965720096833968480370578603438764887312957440],
   [1116823984989429236726362717765071683700951973745644778986938087653170269388800000000000000, 22336479699788584734527254355301433674019039474912895579738761753063405387776000000000000000, 323878955646934478650645188151870788273276072386236985906212045419419378122752000000000000000, 3360399279279304858949989155230904577180197716559117846107364823738650099449856000000000000000, 26504714994876910074709312543049073435742925785814696482646678460204515315417088000000000000000, 165942572078641794395700714096482838632065341738835771181361070838289816878516797440000000000000, 850100253359213832021791103899893170571103026039069006560751030176961966393283051520000000000000, 3642941143734751704673746146598719959816068237761896783967196819300843540816498524160000000000000, 13278452926297966807978036341309424704798698490258631068395573376280959130413847019520000000000000, 41706069694851338770660789566083996381752650170112445594292458043060922073692021719040000000000000, 114056744759158204233531889782315167605833373605325362775958172457733419147998958662451200000000000, 273908546936901206458373930949925790281430327731427865366382366734743803472689265796710400000000000, 581750400049187089307616182608013705477559920472294534943351143135478130754631758564556800000000000, 1099353762175311022792525465098114581580229537407118823928763642373739507307903025833574400000000000, 1858141411722251768381526533222473294457002929876493604069952395350850655002688775992115200000000000, 2822014645689526931612107444733095161086305354646262366199962767700768347600986142580670464000000000, 3866926278131773913241565163142612905006248451103848399283795752346852817715053737774415872000000000, 4798657448115084214107583523085902707883593415391039892390828124630882316195097441065762816000000000, 5411418873657425295384905675536221148323456122375852499087588535111000531170466535332380672000000000, 5563220500398900033583142981284403004034286555874864794197934726698089882228856355159015424000000000, 5229584421422618082397246558541519572055637147999620642241614384044938775579431879455727943680000000, 4507821011455568664465103676240950576614951442319203171567728671611410733102875564806881935360000000, 3572720375877969584444748307742356490259718654144206771133066971134141460600486122384963665920000000, 2610283529846383684076149014824472172929479130682179863451914774462310856408730519647247400960000000, 1762424064506123387168268120448310627183137509328674600522141685268867933718707591265417953280000000, 1102307838451945044590993983509080255106049836952865839788956337002013641296454679371490112045056000, 640119457457309483296445101886024101856674248834981363087109064878677786261940019527017434185728000, 345893569376593922023558725443926757575910452816293705672894779633163849798834077396323421650944000, 174288128423925199970635418464135367348077584009020570180232699132892920230827614176278613065728000, 82058053877223183554705621012190294346096348846435445759435383236900357574721700511237219024896000, 36170239745552754999642146416261018657349172465561203615821285537664994118091587889392567787192320],
   [2233647969978858473452725435530143367401903947491289557973876175306340538777600000000000000, 46906607369556027942507234146133010715439982897317080717451399681433151314329600000000000000, 715325762385729426123235320728528413410459739184085480941133845141855557543526400000000000000, 7819070856241825657860719780859561036204314926855550038484051374674453917702553600000000000000, 65087885265275556335687976511931278259432771129327338977970352709690871445559705600000000000000, 430868463018355110223059224240220385576585613694898854535066679052320539244740214784000000000000, 2338245521842513612702173798470421886418400963887804323905296602839942991680041385984000000000000, 10635367558916049212797430244944066854505231679928472495114528557450558083039290720256000000000000, 41228443021131074784054299266233508790165616432480917302700951609822876318433640710144000000000000, 138001730549720133831155951344460955364147453630436117413853290838178940170961875369984000000000000, 403034771912545857147955874263980484030264270407538182992919150852405728547019658876682240000000000, 1035792137381853808921551043285916526276719936225323879788930934311163477446388710679511040000000000, 2359181590594363998082403908698636193654003950755861672254797180473352845342425680193781760000000000, 4791025713657344720630490932031842638875413893760763525384353024348867281056493583613296640000000000, 8720360363909174910453290926536428871933750719294387840974072977504457311535303080793866240000000000, 14290919843447607012248298515504862977120494334118693753965933257464449205839642775781795430400000000, 21172285322182964198912392092163127278006486160384005067458241854284037892306456890963289702400000000, 28460744438234643852297611635545872675554459356335693777264429331319120698274812185370270105600000000, 34829537024358373371322199942624113998109736918288234523351907492234838981052281388844607078400000000, 38923721729792136896260327368730029714449242066744703914887521777589768906636286701622158950400000000, 39838225503809029946040355936690648916916080167635323981724668265474352349125729676252713844736000000, 37444318699974831803968898427330867420361872762487164614387288180111911003650314849938556583936000000, 32403599687409171720625462592796134766857221889661905398355234752384386592603892470466419359744000000, 25881632098132079462297939728106751768783939880308989723114711198293431199799740394763794251776000000, 19125197621615938534182174933282610716985435361626612174726859640996182633738404061017943310336000000, 13104502118141185008127064968922398448321845080455711840835736524133082866911557583035191747254681600, 8344161531551243225876280714207911530569398719237562754485232902279613431214344355054497685936537600, 4947715119701655962119433989923758389415396202542661898074919346345849087032317951214760430560870400, 2737569322838056014698624464311107405191193325296745775261847760670211163965668835328386506791321600, 1416152881042912807224614077145543895009463485707465828315178818614770157539975409060380977764761600, 686205360903104187558255190255136350220529007117146411374880346304104198354863030608837975960715264],
   [4467295939957716946905450871060286734803807894982579115947752350612681077555200000000000000, 98280510679069772831919919163326308165683773689616740550850551713478983706214400000000000000, 1572488170865116365310718706613220930650940379033867848813608827415663739299430400000000000000, 18061773851464600473777282921793523745115662409180676541234090281566026561119846400000000000000, 158242542250044453123039060955084614625435951615137354146930593875558216987416985600000000000000, 1104347085539559419739523836908250630778322949181636812287333825652489308760761696256000000000000, 6328947672217131197518739372591472764018098774181769777886508686295701218019711647744000000000000, 30453579696842129347404079516883066093252273767015858130057189804083544400545986904064000000000000, 125115270932027647717288931363390148490531349997682657471504689736069947288052631076864000000000000, 444656915102502948568202859520259444629002204800993283973003089294946197708798569742336000000000000, 1381411301135261530588290448896823458869581696093129499846810327551773756988756516185047040000000000, 3783687648219357184968311115275571275680144351127548822445334676307166444603769241531842560000000000, 9202234909713718388816580245818844701313240418736492603239356733380986183129823261868687360000000000, 19992940574026875497909764103649180519012293666483207807056424535159962881658431768740495360000000000, 39004987170046086586059891666657589920620846680864882612219154407707915434784062164948746240000000000, 68642526495287042843039673481187301659661992796119302239967994252098929155513409910230063513600000000, 109405858431580792837546982058702711506206688351310349341433507903534616425397921894774498918400000000, 158499500757431091839800439082783957510562249219357429894039319290566679386696106884649608806400000000, 209400738896543125996273451127792244539948296267056649220915988155297537971704863151484200550400000000, 253046137250437537496745276059447395222252710468434467602796328682212962317734436587324414361600000000, 280483747361186502215907663458397406340287375778663830450189099268132509148561351909827890118656000000, 285918053768764781986914279985668064624807873984965975036346985632791581792818376895969418543104000000, 268706373543207156177138429585475344241368968477929017472179294341184377175516488375797687517184000000, 233367670208487288842497363037168604572443517335461531840228489033038459610132858260337746509824000000, 187719007669707865888187500573947882009529487772331098998283767688861569424758627426554437697536000000, 140158464065490065712633265265923674965724534343310178005447081163251410656113606473270168748713574400, 97336733316920114441583348383405737236648956395670458702228396408630120633791623203526994004908441600, 63001424098776718058428683222610431114275666507074700209730543634953610202665405314706634951989657600, 38078415749489778025994829279493714300139209276300566496716930569586046611813534180216333716265369600, 21531354056391960517283903826341540502268882181308922914052228736839548684341475757701477576369766400, 11410591199698444941284792738131975487940614358983673318486491244898388558247987293536387518005510144],
   [8934591879915433893810901742120573469607615789965158231895504701225362155110400000000000000, 205495613238054979557650740068773189800975163169198639333596608128183329567539200000000000000, 3442051521737420907590649896151950929166333983084077208837743186147070770256281600000000000000, 41447323547819922404669500656648948087357796104765314450034582544964976555275059200000000000000, 381239671485205238785004313181721375058421295466576129136035886496586116769408614400000000000000, 2797516257550233811753392688519268008352517461442409528862039602891189278608172515328000000000000, 16883564752636748425724246176791297666985345971793315533028999764653954359788029607936000000000000, 85689730978277395206100539988131889137232744248362203375265725537834637574846201987072000000000000, 371935683566604038395706044343046531876211449800130894615683797019290526828470569271296000000000000, 1398859357184743715412377725217469056434822830678121810259629661295347987947546201817088000000000000, 4606810973180958745788881711188521571969868312807237359817050301687649107182251050123919360000000000, 13398848152576317038469882113292821585907483092315465131946704531136340356365644759910318080000000000, 34663523518416663917314918932786163678895676423019621681298683930037008126152328663730749440000000000, 80248641431239186273022524285431011421184075925724945827001741453914267099180546073380782080000000000, 167114771799403386856493886227349773166951726753758729424010156672645611829633499283597557760000000000, 314460910690365429459234688795370213193438008875051230556310440770491142485905189713316990156800000000, 536816406219005295277908571005347656693893852197835409399457711931569410868845345235009116569600000000, 834336240130641805063719558710348584015172040913625277909265218334703548981283456339135378227200000000, 1184442358907785789264374322862436897063900567611371382125981776334778633079601014013003667865600000000, 1540374030262928905311074471219828010566840146104709347560609692290345104713183154797389073612800000000, 1840190623069975264578818731702448593619532928365749910339575457859377170315605111509338925563904000000, 2024553902912261764969182377901889869879579983778203643606858704395216403497334755382550564175872000000, 2056201887586440938217901709696657160139432605263214269191133023447361507394012083349366962651136000000, 1932222897478092802938986896298132818422761495424507848536556473090412549996223277375408488579072000000, 1683613696873770423477487913423653116954205098544825098396274650693545719096540693007967310577664000000, 1363075593056118231082250214617837591644153561533248342415971402085615058802213594850743024056742707200, 1027431178165042582523759147981859691598156537882020728361238670086457110035121300485177265724221030400, 722390274772905088979279831436004065730524479467561232219502256627602021431826248260670055215058124800, 474655969327283980105496551574031203815396285362746867554098286988517182124085043107953806246569574400, 291976417912852556601733245977285166980068560840062401292494665813708777583560611273963031170855731200, 168432479605186829911660298033156969432174571765912332719133062540639609492047392373320258211540893696],
   [17869183759830867787621803484241146939215231579930316463791009402450724310220800000000000000, 428860410235940826902923283621787526541165557918327595130984225658817383445299200000000000000, 7505057179128964470801157463381281714470397263570732914792223949029304210292736000000000000000, 94539894878678511175044421633958494739741385212217994304430300411899298750608179200000000000000, 910911424130311536920334135614999533804728455172914432269186355972263089587355648000000000000000, 7011417880438451710817688621016516095142440360535017401225143590511639859764005961728000000000000, 44449398173922249629058889272558218834541904885419887265979156141500226818897378017280000000000000, 237317079345383471473807014006358411953962757563438926441440464452310660373415641219072000000000000, 1085205214567397780778822382724759927368461373108903232485991131829913661541904222781440000000000000, 4306465251517334266281823851840694695026426297726480916232697987614664511556995344498688000000000000, 14987215163276580269397386248395072905943846792898598367376432197028055541158020764401664000000000000, 46136196538352502277966522048854345426773713782941840693777419357469781291535913822799790080000000000, 126528242214046532275685317761191955479999308414478280830947879059835906348885860254377574400000000000, 311016170619188830699927419217032883171479093503960438406351944799764879080518377185298350080000000000, 688780109638782782570272624123232398575473537972889233082031300158323328100391673027310387200000000000, 1380508139913231660348696847533341791265519681782375721988756159817667376470321752904550894796800000000, 2514101523782920491263350723174778553532834596143816392654977409165398333091920783559505215488000000000, 4174928520007030492672616886377359376571655223180432494198552948886730127313729272618037752627200000000, 6341950400776671953694901102032629699759110994677740467445455807299954707552108200699640152064000000000, 8838245427600542446339310954793987343814521038162652154484210645866695146006897467491732999372800000000, 11330258738122365915746573851055192153466075333168460841289827595722225458256038263226064751820800000000, 13394378501099734627159415912225961921081870444865631988546311029369535790828695180501844253212672000000, 14636063954363666335984952138912807809610705765462394943228142579833985129997490594592483086172160000000, 14814875548071966746102477844024664911627266235363085475842794412247713289366756476656916755382272000000, 13920299478939432138872904619048851927432899418910482937121918537621065860861247186658955393761280000000, 12165774289495036710575480094887778858758894330065809768310423229780364144905938128252361773392540467200, 9908307843332158402659737107911540160237874796283842534779255362640577859078582128373342971711455232000, 7533972305343708679348412264645387194072009584276890160793320699054482222866737176830806514325048524800, 5357730744219231129887340474337014275363720470530443615502382247843627792147647192499582018210758656000, 3569531232693702379231523817085610108721516785901859538293247552984879449890797264458789034059313971200, 2231676400305621246239105398880832556882871085359045546958536966075943155157859162061397356810600448000],
   [35738367519661735575243606968482293878430463159860632927582018804901448620441600000000000000, 893459187991543389381090174212057346960761578996515823189550470122536215511040000000000000000, 16305630180845666856204895679370046582033898816686413773209296079736285933076480000000000000000, 214455023428747956323388894315732987085776133447469256338358489231356539950858240000000000000000, 2160050820512478683181953585710977594934460797076970658211941103855118358539141120000000000000000, 17402262050232264156188425577329187867753075562132958058239082492705691753615301017600000000000000, 115621521202072331928045098149569422147211953301980997698070319750061196593054141644800000000000000, 647814190713612474148775418758811723290666132274166658816823477726913416472807499366400000000000000, 3112945544502219497630364699261574892614183538676326150935577067008089923685528161484800000000000000, 12999324996963425850238067044631760881246385582128267867371537704120480715001552279961600000000000000, 47673156658587562394090853623729248153354161952026750724840998779664652758018592906149888000000000000, 154870880793247318234822044694035771265443531151069004458385979448264876996067917735919616000000000000, 448868506455530645864139311540761008574473941304590357429299626947488411578228480285868032000000000000, 1167753610002997989725037066711768269406488697633857286143168197692848743985959830684696576000000000000, 2741067687841324982259663818417452760041906396935821091095285428921613387516283589805211648000000000000, 5831519344810044379807575820290082308557810461670521028075240075829595105806919312656102850560000000000, 11289036737692971510459264197548488012438985614234190192233906209157492965481062949601966817280000000000, 19956015868970569153529617830640036787920487071354892344593400941479814938894240536114904432640000000000, 32315132536398349965441617911250575280289788646308972371569873655622209318684629752647809761280000000000, 48072842586898290399353221107096290851046417012952400041908074159447124944007897955051723816960000000000, 65871572360451005317122961152518986391358985706109868980117707720394062096733241625983984022323200000000, 83340760158535006095720375882626961156264142943856844280631714799056198643312525507069334677094400000000, 97580673000196178871692556239002717014367969790997601096566861278639679305117200473140935576780800000000, 105960370689820706130595242998307601039027113169644208769934913124529549996129718895415130482278400000000, 106923431818039094799598017921574187300655066218765297994308307582315935117343990354051173921587200000000, 100458355222043816373444464334027359331550918640353169616466612923652719556013274092900579448968970240000, 88040074837932990353262410789473800831765318938670022172327369396860168019797313136717572334126366720000, 72097684425393712994145383797345215720188955618315382866443941104019352466788792303544660179822837760000, 55264433809204207152794124078946875085924538916741029763011043079216645969778842084043117959021854720000, 39715929612802791817173764358578028584477866513784246277945381730960716401919110819343471568842915840000, 26801902894456554166543825481961981627273891138998893511793195982108385205554331994480176061907520716800],
   [71476735039323471150487213936964587756860926319721265855164037609802897240883200000000000000, 1858395111022410249912667562361079281678384084312752912234264977854875328262963200000000000000, 35309507109425794748340683684860506351889297601942305332451034579242631236996300800000000000000, 484008682248503291755032529574929981806014699292121425141901900899091974383153971200000000000000, 5086633907214006010705405859022536336096145948106706137775431496052999870714426163200000000000000, 42807792741514322689759424324009431012348027098822233009452286632157755187033096060928000000000000, 297455039003436324726427234121873153249358927261466229755677011889121635306887706574848000000000000, 1745125941104594009785953023627242502586891471972642131087588858553992566088222587748352000000000000, 8791886404511070699740718868054438447944304146696326122929138450101425901636840658567168000000000000, 38540514216966043987651700737289192341387037445476148822673094438404794932068559332835328000000000000, 148565779567239766433198076836216878157089289390530262219219970725635136440301582133000929280000000000, 507964525313512176928997485086408430402796346830265301694330384283110808484570376317886791680000000000, 1551596584112623095008953767995769450296379684872295542649625343374732466510945822580639006720000000000, 4259797994695930345025271721810893870723990917727977850122380157193762076060923901793670266880000000000, 10566231636757948741924859152958565103895776618743958606256193519304053458203248861891558113280000000000, 23786419117277947177148870954131492328610283535739573385848468616168442154152790581189716790476800000000, 48790227185568320214242285005492969362696095693460057545557807691421608271033007325517250874572800000000, 91507022891379208261394715513698349653969518127353205120740957562529313235914598321089785574195200000000, 157419547291833535505413653650243672799373736647597661039211881620877522890316581346449990405324800000000, 249103997028421393135880573413517688623276890270398597360523675558818069900882348111859083431116800000000, 363537159698628628498432647862683976038543557808916390535137642496269019683446334770345586502664192000000, 490459064029829481823127841139299020868579703429908122028116767751927598899192795511033669208768512000000, 613068064424184751408718882723922803951130199094973651489228360173434429338222566727590837452013568000000, 711493847390176482946565385936103053243811303587901628647117581795223653865113382914765501121953792000000, 768144382657590605784742636281842943094766578148398400569896214968276276841081736130335929157025792000000, 772916518450061961519066352187198103233178669342640101037972564993183987050131217502070086538192171827200, 726125078875081051093776044129937415314875229611617755775240167955567201877416070854945618178990093107200, 637995820201496815764715074555922754919392566182600291239555952805346949294278395561279212843000712396800, 525123528650916077666634589938425734210359884974895258239639273314888882580967702474062054776305300275200, 405533181252139438246061709352080331997928191462128467502603989199133712681510444913159376672335803187200, 294288499246047371187039726219537464608803904205615565813553170067615225781094430970780985713271985143808],
   [142953470078646942300974427873929175513721852639442531710328075219605794481766400000000000000, 3859743692123467442126309552596087738870490021264948356178858030929356451007692800000000000000, 76229937919438481981994613663772732842692177919982730034532446110854789907401932800000000000000, 1087268355050668981405636254802136826663489980712440035555827758101516771379694796800000000000000, 11901807815250839130539550907011219931301550826179694632630487368397285134611723059200000000000000, 104439807732752863351536277701390169733714585363714551157139786877457940494161513807872000000000000, 757529666670128878685912428421474283422980459768848932389432249837479338224777175236608000000000000, 4644365213614384581797541320719669698489420210194453677055401066803073419031970020589568000000000000, 24479374893766602073760097608279623299978075528217136759621047691285432015916604481077248000000000000, 112398928501155809412654902233448680089177650413174924270822757565288437455484464064888832000000000000, 454367142858692852743569314668581032304706564365883436218505123919249610573238155011717857280000000000, 1631135729311348879731032342297221849053823129433371148495344717056484472424581868785730846720000000000, 5237642454170380998059321361345988071158830735310595852319156030857287540226121314877329899520000000000, 15135021200964956769223325950383244921879673247681270134196398781221391462208147135519858360320000000000, 39563154686811403722530104767871123712024803747978442185403869450963648483863081924649738567680000000000, 93976096441009212282396934994052630381637372309691105463839374868180486011513166235096111592243200000000, 203647140567457465372530049637850845413216064989820284516811055257711215801903393575963783384268800000000, 404010900741296291540501011485387930682719168764046302259385642379090782257843422679568426519756800000000, 736072389136838389968870587976575858540807241767361779763808220526795863943064283049366454586572800000000, 1235057838001519721840295278504521289443752777644241393430603843598468202347998398885188630426419200000000, 1913421554797743694450478532902674088236893589825704091233080824358889481672291638323793177757089792000000, 2743575823717480114113191781337360763124170963991341883022098407434838788597445945243270293537947648000000, 3648855208605117161305235522968015473947791155709376475171685710463321634498174633178705273173311488000000, 4510413832303553006275621924999175143916057643362975777922493641696297262874102473834964833731084288000000, 5191935699396308331180932189210331486453503278179250701179723313789794667093903563832228606589796352000000, 5575488205303767992373805330576882137094983142160609287027200908898587466403126036991230332531431492812800, 5595331124560573713112236730977216350501845756054693002899099428250670749252357407268849238643060192051200, 5256213799258905898418188926454798747298008971994630695272356968351653805768693682594085256319017890611200, 4629246890042393946249106491942095562548415756642673701230323524627894493212544344161651461826047849267200, 3828226459815291050095782083486450463563042783964685275413044994634119790331517049134186492796974451916800, 2976949732058441040108001342825261426302493711488388224697376854653039594994541184042339427870759408631808],
   [285906940157293884601948855747858351027443705278885063420656150439211588963532800000000000000, 8005394324404228768854567960940033828768423747808781775778372212297924490978918400000000000000, 164110583650286689761518643199270693489752686830080026403456630352107452065067827200000000000000, 2431860898102351272672043200578894720872541169612134374997563292046947284259595878400000000000000, 27683543062048090219228968738704074761417739144783635023061142040372033770304097484800000000000000, 252876673009221942220094566938393789303870485697427619897881220623496114675119508422656000000000000, 1911237399691408080186712258997116984247056301109578371648754505365997283880711447642112000000000000, 12222573130850458957013601123861128575992464163902766624315433637841592763152027556511744000000000000, 67269320135726055261030333400911616808677063957101550453975488496883362600943820296159232000000000000, 322870154310712957143603055917507231005175832132813893335544053190738819167779616798539776000000000000, 1365836859874936413819260528097631514677034511570062183353031001198031343529638961475611525120000000000, 5136803146534025576366192311370440231072372280611282965271529863346577857287313730799046492160000000000, 17299784321768161311373655397313375330713081355448080364230724519386041355943841298341408276480000000000, 52491141052719918513667867674996919772679311335014634820026159673570801445744801245063974748160000000000, 144241966578428177302852992706333887942404242609398309592502201983293733752324950495439272017920000000000, 360592965901918462266026543125418076767395989825273528423124431789008131574293940578063633455513600000000, 823338882251779539659635250175914606968441244573976470175483536825347680000345354280016347870003200000000, 1723031268775905047630745212046042603842439246951468299653329696928074870964245479595739273651814400000000, 3315244683632033430740884649786029605119964650595169921737931563958401406205440465061987898045235200000000, 5881205321210552903968096057600859678306775918128193605706264864603471117021462555725578230143385600000000, 9643936212037817959670211137891491243489307509087046071138720147398138780911396057496478660341792768000000, 14651949250133778475741916564558214946383359111814242527878685634130211539029008600298671691890950144000000, 20669380170410491677579595031009091485243736612583314010007984362554249561007404398778497501560307712000000, 27128310447605086553804227982899782921139644200760147186659419998257213500020831770998312568560287744000000, 33189302077108496829430730922782385724243395262753716787000176582091838636680953539111851004094578688000000, 37916070744474412035809010098152155756621196405885051516295635658073494447984698247368888539902885914214400, 40516124129992532047989064005824264865405156340416770300646374732825785902929595597945190345550842350796800, 40560821782436076854754248865730168601598710393060652705407999345182141192619337106342487903345122580889600, 38099980761658874851090347863871609404052481923499194439198283527218660102484263294891839510950691261644800, 33629502219381911610452948543759265579696810387466450867318412750101314553415952545676145687207841523302400, 27932441555432165601487801165807303656133960547546912215833067925268055847476910233769671404126449206034432],
   [571813880314587769203897711495716702054887410557770126841312300878423177927065600000000000000, 16582602529123045306913033633375784359591734906175333678398056725474272159884902400000000000000, 352380303743864712771901964709235417641324366756225840665958705416328283397554176000000000000000, 5417444120694892662627894126725905551476622061986891649767765143008414302011287142400000000000000, 64038930518739492354034525311196634736801481048560665123085120434771872159390236672000000000000000, 607986751293007502950022977629757099071304339136314848069230532523550494753132501794816000000000000, 4780454508928833605977208172569734695107277109785997918550912502064515982287439921152000000000000000, 31834813972746336013367112359555069510762847265322508512253907484982143888768585888169984000000000000, 182627817769689804149426988823255098091529964178510064308274898904587508522477220391813120000000000000, 914580062831545700667843216897102728600591488376267949234691692314358166416126061666369536000000000000, 4040901130695758652893530229562220818234484331824491912747433966643183731005484785786578534400000000000, 15889366701736352408035915611721293514128218198380233865974275400472684153997811383210354933760000000000, 56007142689979244540220916539418272775382041530820744381746430352764345882479982385165657702400000000000, 178048191190101462583604230934905314490961033722671187554533308511540502701249841155045861621760000000000, 513163162908883420644764262905156071329760462511722976211696985799992261747444155689923824844800000000000, 1346973749260477855428750954743070427429653272884111301225979542582504719351169977084282603674009600000000, 3232697507373687323915446515930622210893672723568987866345697288047016603159918698423005856399360000000000, 7118521422623422809283435704754026759375269831953572704104252981904826762397610391138469054670438400000000, 14427312070427679715073525130844433659805957001627568686460469726341581624700354636062389585313792000000000, 26987829172612818697390423726571330524532598108333501951912481827097609917689544203834147913439641600000000, 46713241190846111169920168223659509557546514968299947739239489831453163048876519689613564308944322560000000, 74991026375325414907772578687595832424723783919696982223073388731824120380121428158025685583825731584000000, 111893220880608054807432007790256915930920237573184470275927570859743241434540530270143511699558236160000000, 155483397056790082331060328115323160753348760161255358621356241787257461961433865309312398132441513984000000, 201582834717775206729233534605190030080081514010369464017132534713288111110678465087006529599695749120000000, 244268410953615583039375575763855453806956119416311220737562752593097677384575344580552660606624746333798400, 277101402250242702510184525893030656021250874531627333840275039021734518623595431100735608654007873044480000, 294744367352374992305729274861213694111717408045861378444794283778217491864022086003990980179571963959705600, 294397743014482706850836788935147360225421437532564870884983899520758595786359511796289318135836545384448000, 276519272266732771610150584552474439432131004265531096590577132804954313605676581915389146972922153690726400, 244576253816491328437139490446074458285299346249993727175704220607105507403752486683616038750692175815639040],
   [1143627760629175538407795422991433404109774821115540253682624601756846355854131200000000000000, 34308832818875266152233862689743002123293244633466207610478738052705390675623936000000000000000, 754794322015255855349144979174346046712451381936256567430532237159518594863726592000000000000000, 12023339856748065493793955880383269855207432619328046533716659979803644687879766016000000000000000, 147383121604817282219740622145649327565640380446563390959592107843743979366774734848000000000000000, 1452243183536328001393989948815768585573704407122400079335204910354996156377560084643840000000000000, 11861334530850078953573940583016148339968463227308665393251604765270279490844116301905920000000000000, 82124386262019815085036487008256457159017570953397267767117930817746550894996506814709760000000000000, 490271767819659943845711037443657562479094352619936142777944198066924265464496878696529920000000000000, 2557374777350213298182152758816288638728255985027520159510062694951577000824230817237565440000000000000, 11780491626139108775041988483417346109574184907025757947513631203526482100379346690548904755200000000000, 48341571827772059317741842952858296095377572859994758303253885942187477808746020128585836134400000000000, 177995414549003085973703537597245378345194166926861234401274815441129438086885877309351185612800000000000, 591672329315677964572502148253670380827178858681750244340972855441142428162797170770342995558400000000000, 1784877171023698222896366091425071744569066170243491279250941501188784675078191557961663591219200000000000, 4908566267681770415968004745175656178100412395281937928639731947413528951610140330850526957666304000000000, 12354867654589520022208718361647014270077473090475751003372209882993858431916341345913331318259712000000000, 28561112729738322567378255553183840867887717129102898916347080230250043814268184700441319362789376000000000, 60829792103161545508905668703534655925084126039510800438020940931837465684832691238901280105562112000000000, 119694629899739375676002280476248773702931402912710606832606218825702166822034596389461036592267264000000000, 218146430979881785006482695370432261630326706065883581003719488035779676631491117641474801730353889280000000, 369094988353746031760050093137248630249322551763429257541462115916680693901973577318003573286460456960000000, 580984930016334461753023169791035494237554146442092495434500161814544397429659648051991401797590712320000000, 852470688131706057731084805489641411049433891089023276249947750569756463543266381737321531781477826560000000, 1168085241251509983942252797847545182949521771113672979887809364442440476057061196181450088306840698880000000, 1497244713436834266530573719122412739734724125580676395968428501588026927993128573195513340771051992252416000, 1798183899263875570995415668740535449302085724156995232388871064111136796619569476294553660614030695333888000, 2026569818059141292687067433643639866447554468692243276411158537215074598100709925904319660013869265321984000, 2146379051594833693831397837023641445241371823539754945606151588995323070076943418601805913404134326796288000, 2139302275130532033253821216117721878705269921631393881566143166969167450550064019590251748591691425120256000, 2009268199882255308360069815081852718463775588133190271545845304335442367610189003080303985267821104563486720],
   [2287255521258351076815590845982866808219549642231080507365249203513692711708262400000000000000, 70904921159008883381283316225468871054806038909163495728322725308924474062956134400000000000000, 1613086956367452096924195444129416816496837385183469527819342000778031784932252057600000000000000, 26591315015771637070297390343334867447526009203128232106335697622105259008999188070400000000000000, 337585100073221407473751623032777435348716298350937132315782442678240794010389472870400000000000000, 3447778385626194441010675023073905365968594128584196395903611175857521544442104120344576000000000000, 29211230938244026301032589455314629115293522666175597267939798861429732325755809804845056000000000000, 209973513437494862470553144175468275795877641505935443213892902003142312468205239097360384000000000000, 1302484975544003013507436149610627413434384713440691082233852234076346672120720238571421696000000000000, 7065587399932602772157749893250666412468546208301810997530239173114859508696257893945573376000000000000, 33877916576018812575592208805566682719880725694183235974735067499539676087891148866828013404160000000000, 144830790275750881788265952133703476446058641964652726085123516621032935877049509569385526722560000000000, 556069064753731711393263707811707145778509605764283331849856909604543516145643891323867852963840000000000, 1929205919654517070765116057280559718158145187247474040281750113714100309663539911771720473640960000000000, 6079732742657211552011575469228418975732665711716763954121928324573059834377614520999248826204160000000000, 17482916442989039896376004301872578001477257015183114170682934812172174609495090202283384415820185600000000, 46056017009623006711806197587716115114770835220554994833850220531603680639603239725159379445062041600000000, 111537015982067794481246694956862532874637751263933270493162865118810502875099708711918968376813158400000000, 249093125514222276685011398246481217739663195030162291619326210760774499095221325361478468292417945600000000, 514429065698550247518621718083454728624205458110613315048585986590342409935242034421686201583507865600000000, 984929019035467755777757737038386611641500450703246921251441751791289867634906226602443523709388980224000000, 1752252902637498820295515100911283805517934007808944412092210025620008608288717076008130991055442018304000000, 2902785994459557485221231444747700910088351457279179351551200058963724266015300407636277545521586896896000000, 4486454742910723590574586671876719938245524511669272452578927586135905787342557503087956252786178392064000000, 6481049949454767819914294047021746011547728590128994605654347553520846706839694065133478885199366324224000000, 8765441370041452969447820528730545608319142308792623055824151951680163059105955370351374269705156561364582400, 11116731757192879193391831932349869883776359459350640555478219801654309674452962764893512981849129288623718400, 13240551443472502128273887586647669297544620284195215215265769662865485854416354202150794940142803784145305600, 14831276646206938232007516668730478638832642009159435579152767742804544434132594678994984044909727972746854400, 15645299944103438729457919933188159086658265425899020537305195831888163168699365163652774558493384819238502400, 15562757281612398565132556534731795519545628598245758952259273622677883065007747819494520804414302666176331776]]

theorem row0_ok : checkRow0 esTable (Nat.factorial 60) 30 = true := by decide +kernel

theorem psTable_ok : checkB psTable 128 (Nat.factorial 60) 31 30 = true := by decide +kernel

theorem esTable_ok : checkTable esTable psTable (Nat.factorial 60) 31 30 = true := by
  decide +kernel

theorem moments_ok : checkMom esTable moments (Nat.factorial 60) 31 30 = true := by
  decide +kernel

theorem moments_spec {d : ℕ} [NeZero d] (hd : d = 128) (j : ℕ) (hj : j < moments.length) :
    momentSum d 31 j = ((moments[j] : ℕ) : ℝ) := by
  have hlen : moments.length = 31 := by decide
  have h := momentSum_eq (d := d) esTable psTable moments (Nat.factorial 60) 31 30
    (Nat.factorial_pos 60) (by omega) row0_ok (hd ▸ psTable_ok) esTable_ok moments_ok j
    (by omega)
  rw [h, List.getD_eq_getElem moments 0 hj]

theorem cover0_head : cover0.head? = some 0 := by decide +kernel

theorem cover0_last : 961 * cover0Den ∈ cover0.tail := by decide +kernel

theorem cover1_head : cover1.head? = some cover1Lo := by decide +kernel

theorem cover1_last : 961 * cover1Den ∈ cover1.tail := by decide +kernel

theorem dual_lengths : dualNeg.length = dualPos.length ∧
    (addConst dualDen dualNeg).length = dualPos.length ∧ dualPos.length = moments.length := by
  decide +kernel

/-- `Q ≥ 0` on `[0, 31²]`. -/
theorem dual_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 961) : pev dualNeg x ≤ pev dualPos x := by
  refine pev_le_of_checkCover' (D := cover0Den) (by decide) dual_lengths.1 cover0 cover0_ok
    0 (961 * cover0Den) cover0_head cover0_last ?_ ?_
  · have : (0 : ℝ) ≤ (cover0Den : ℝ) := Nat.cast_nonneg _
    push_cast
    positivity
  · push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem cover1Lo_eq : (cover1Lo : ℝ) = cover1Den * innerRadius ^ 2 := by
  unfold cover1Lo cover1Den innerRadius
  norm_num

/-- `Q ≥ 1` on `[(13 - 351·2^-48)², 31²]`. -/
theorem dual_ge_one {x : ℝ} (h0 : innerRadius ^ 2 ≤ x) (h1 : x ≤ 961) :
    pev dualNeg x + dualDen ≤ pev dualPos x := by
  rw [← pev_addConst]
  refine pev_le_of_checkCover' (D := cover1Den) (by decide) dual_lengths.2.1 cover1 cover1_ok
    cover1Lo (961 * cover1Den) cover1_head cover1_last ?_ ?_
  · rw [cover1Lo_eq]
    exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)
  · push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)

theorem dual_numeric : 25 * (128 * dotN dualPos moments) ≤
    2 * dualDen * (13 * (Nat.choose 128 31 * 2 ^ 31)) + 25 * (128 * dotN dualNeg moments) := by
  decide +kernel

theorem dual_numeric' {d : ℕ} (hd : d = 128) : 25 * (d * dotN dualPos moments) ≤
    2 * dualDen * (13 * (d.choose 31 * 2 ^ 31)) + 25 * (d * dotN dualNeg moments) := by
  subst hd
  exact dual_numeric

theorem alpha_arith {d m X Y S P N : ℕ} (hm : 0 < m) (h1 : 2 * m * X + d * N ≤ d * P)
    (h2 : X + Y = S) (hnum : 25 * (d * P) ≤ 2 * m * (13 * S) + 25 * (d * N)) :
    12 * S ≤ 25 * Y := by
  have h3 : 2 * m * (25 * X) ≤ 2 * m * (13 * S) := by nlinarith
  have h4 : 25 * X ≤ 13 * S := Nat.le_of_mul_le_mul_left h3 (by omega)
  omega

/-- **The acceptance rate.** At least `12/25` of the signed 31-subsets of 128 positions have
operator norm below `13 - 351·2^-48`: `|I| ≥ (12/25)·|shell|`. The certified value is
`0.48027`. -/
theorem alpha {d : ℕ} [NeZero d] (hd : d = 128) : 12 * #(shell d 31) ≤ 25 * #(innerSet d) := by
  have hr : (0 : ℝ) ≤ innerRadius := by
    unfold innerRadius
    norm_num
  have h := card_inner_ge (d := d) (e := 7) (by rw [hd]; norm_num) (by norm_num) 31 hr dualPos
    dualNeg moments dualDen dual_lengths.2.2.le (dual_lengths.1.trans dual_lengths.2.2).le
    (fun x h0 h1 => dual_nonneg h0 (by norm_num at h1; exact h1))
    (fun x h0 h1 => dual_ge_one h0 (by norm_num at h1; exact h1)) (moments_spec hd)
  obtain ⟨h1, h2⟩ := h
  have hden : 0 < dualDen := by decide
  rw [card_shell] at h2
  have h5 := alpha_arith hden h1 h2 (dual_numeric' hd)
  rw [card_shell]
  unfold innerSet
  exact h5

end Alpha

/-! ## 8. The annulus and the factors `g_8`, `g_7`, `g_5`

The annulus `O \ I` is reduced here to one frequency. The one-frequency mass bound itself
(`annulus.md`, the Fourier bound `β ≤ 6.825·10^-6`) is the hypothesis `AnnulusOne`; Lean does
not prove it. -/

section Annulus

variable {d : ℕ} [NeZero d]

open Classical in
/-- The signed 31-subsets whose value at the `k`-th odd root has modulus in
`[13 - 351·2^-48, 13]`. -/
noncomputable def band (d : ℕ) [NeZero d] (k : ℕ) : Finset (Fin d → ℤ) :=
  {c ∈ shell d 31 | innerRadius ≤ ‖eval c (oddRoot d k)‖ ∧ ‖eval c (oddRoot d k)‖ ≤ 13}

open Classical in
/-- Every odd root sees the same band mass. -/
theorem card_band {e : ℕ} (hd : d = 2 ^ e) (k : ℕ) : #(band d k) = #(band d 0) := by
  unfold band
  rw [card_filter, card_filter, oddRoot_eq_pow]
  refine sum_shell_eval_pow 31 (2 * k + 1) ?_ (oddRoot_pow 0)
    fun y : ℝ => if innerRadius ≤ y ∧ y ≤ 13 then 1 else 0
  have hk := coprime_odd_two_pow e k
  rwa [← hd] at hk

open Classical in
/-- **Annulus, reduction to one frequency** (`annulus.md`, union bound over the 64 conjugate
pairs): `|O \ I| ≤ (d/2)·|band|`. -/
theorem card_annulus_le {e : ℕ} (hd : d = 2 ^ e) (he : e ≠ 0) :
    2 * #(outerSet d \ innerSet d) ≤ d * #(band d 0) := by
  have hev : Even d := by
    rw [hd]
    exact (Nat.even_pow' he).2 even_two
  have hbs (k : ℕ) : band d k ⊆ shell d 31 := filter_subset _ _
  have hA : ∀ c ∈ outerSet d \ innerSet d, 2 ≤ ∑ k : Fin d, if c ∈ band d k then 1 else 0 := by
    intro c hc
    rw [mem_sdiff, outerSet, outer, mem_level, innerSet, inner, mem_level] at hc
    obtain ⟨⟨hcs, hle⟩, hcn⟩ := hc
    have hns : ¬ Spectral (· < innerRadius) c := fun h => hcn ⟨hcs, h⟩
    unfold Spectral at hns
    push Not at hns
    obtain ⟨ω, hω, hlarge⟩ := hns
    have hω' : (starRingEnd ℂ) ω ^ d = -1 := by
      rw [← map_pow, hω]
      simp
    obtain ⟨k1, hk1, hr1⟩ := exists_oddRoot hω
    obtain ⟨k2, hk2, hr2⟩ := exists_oddRoot hω'
    have hne : (⟨k1, hk1⟩ : Fin d) ≠ ⟨k2, hk2⟩ := by
      intro h
      have hk : k1 = k2 := congrArg Fin.val h
      rw [hk, hr2] at hr1
      exact conj_ne_self hev hω hr1
    have b1 : c ∈ band d k1 := by
      refine mem_filter.2 ⟨mem_shell.2 hcs, ?_, hle _ (oddRoot_pow k1)⟩
      rw [hr1]
      exact hlarge
    have b2 : c ∈ band d k2 := by
      refine mem_filter.2 ⟨mem_shell.2 hcs, ?_, hle _ (oddRoot_pow k2)⟩
      rw [hr2, eval_conj, Complex.norm_conj]
      exact hlarge
    have hsub : ({⟨k1, hk1⟩, ⟨k2, hk2⟩} : Finset (Fin d)) ⊆ univ := subset_univ _
    have hsum := sum_le_sum_of_subset (f := fun k : Fin d => if c ∈ band d k then 1 else 0) hsub
    rw [sum_pair hne] at hsum
    simp only [b1, b2, ↓reduceIte] at hsum
    exact hsum
  have hsw (k : Fin d) : (∑ c ∈ shell d 31, if c ∈ band d k then 1 else 0) = #(band d 0) := by
    rw [sum_ite_mem, inter_eq_right.2 (hbs k), sum_const, smul_eq_mul, mul_one, card_band hd]
  have hsub : outerSet d \ innerSet d ⊆ shell d 31 := fun c hc =>
    mem_shell.2 (mem_level.1 (mem_sdiff.1 hc).1).1
  calc 2 * #(outerSet d \ innerSet d)
      = ∑ _c ∈ outerSet d \ innerSet d, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ c ∈ outerSet d \ innerSet d, ∑ k : Fin d, if c ∈ band d k then 1 else 0 :=
        sum_le_sum hA
    _ ≤ ∑ c ∈ shell d 31, ∑ k : Fin d, if c ∈ band d k then 1 else 0 :=
        sum_le_sum_of_subset hsub
    _ = ∑ k : Fin d, ∑ c ∈ shell d 31, if c ∈ band d k then 1 else 0 := sum_comm
    _ = d * #(band d 0) := by
        rw [sum_congr rfl fun k _ => hsw k]
        simp

/-- **Open premise (one frequency).** `Pr[13 - 351·2^-48 ≤ |c(ζ)| ≤ 13] ≤ 6.825·10^-6` over the
shell: the bound `β` of `annulus.md`. Not proved in Lean. -/
def AnnulusOne (d : ℕ) [NeZero d] : Prop := 10 ^ 9 * #(band d 0) ≤ 6825 * #(shell d 31)

/-- The annulus mass bound `|O \ I| ≤ 64β·|shell|` with `64β = 0.0004368`, so that
`64β/(12/25) = 0.00091`. -/
def AnnulusBound (d : ℕ) [NeZero d] : Prop :=
  2500000 * #(outerSet d \ innerSet d) ≤ 1092 * #(shell d 31)

theorem annulusBound_of_one (hd : d = 128) (h : AnnulusOne d) : AnnulusBound d := by
  have h2 := card_annulus_le (d := d) (e := 7) (by rw [hd]; norm_num) (by norm_num)
  unfold AnnulusOne at h
  unfold AnnulusBound
  generalize #(outerSet d \ innerSet d) = X at h2 ⊢
  generalize #(band d 0) = B at h h2
  generalize #(shell d 31) = S at h ⊢
  subst hd
  omega

theorem card_accepted_le {A : Finset (Fin d → ℤ)} (hA : Sandwich A) :
    #A ≤ #(innerSet d) + #(outerSet d \ innerSet d) := by
  refine (card_le_card fun c hc => ?_).trans (card_union_le _ _)
  by_cases h : c ∈ innerSet d
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_sdiff.2 ⟨hA.subset_outer hc, h⟩)

/-- **The inner set fills the accepted set up to `0.00091`**: `|I| ≥ (1 - 0.00091)·|A|`, from
the sandwich, the acceptance rate and the annulus bound. -/
theorem inner_ratio (hd : d = 128) {A : Finset (Fin d → ℤ)} (hA : Sandwich A)
    (hann : AnnulusBound d) : 99909 * #A ≤ 100000 * #(innerSet d) := by
  have h1 := card_accepted_le hA
  have h2 := alpha hd
  unfold AnnulusBound at hann
  omega

/-- `k` independent accepted masks all lie in `I` with probability at least
`(1 - 0.00091)^k`. -/
theorem inner_ratio_pow (hd : d = 128) {A : Finset (Fin d → ℤ)} (hA : Sandwich A)
    (hann : AnnulusBound d) (k : ℕ) :
    99909 ^ k * #A ^ k ≤ 100000 ^ k * #(innerSet d) ^ k := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (inner_ratio hd hA hann) k

/-- The accepted set has at least `(12/25)·C(128, 31)·2^31` elements. -/
theorem accFloor_le (hd : d = 128) {A : Finset (Fin d → ℤ)} (hA : Sandwich A) :
    accFloor ≤ #A := by
  have h1 := card_le_card hA.inner_subset
  have h2 := alpha hd
  have h4 : 25 * accFloor = 12 * (d.choose 31 * 2 ^ 31) := by
    subst hd
    exact accFloor_eq
  rw [← card_shell] at h4
  omega

end Annulus

section PoolBounds

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω]

/-- **Pool run-out, L4.** 172 uniform independent 130-bit candidates of which at least
`accFloor` words are accepted: fewer than 8 are accepted with probability at most `2^-79`. -/
theorem pool_runout_L4 (hΩ : Fintype.card Ω = 2 ^ 130) (Acc : Finset Ω) (h : accFloor ≤ #Acc) :
    #(poolFail Acc 172 8) * 2 ^ 79 ≤ Fintype.card Ω ^ 172 := by
  have h1 := card_poolFail_le Acc 172 8 accFloor h
  rw [hΩ] at h1 ⊢
  exact (Nat.mul_le_mul_right _ h1).trans failNum_L4

/-- **Pool run-out, L5.** 165 candidates, 7 masks. -/
theorem pool_runout_L5 (hΩ : Fintype.card Ω = 2 ^ 130) (Acc : Finset Ω) (h : accFloor ≤ #Acc) :
    #(poolFail Acc 165 7) * 2 ^ 79 ≤ Fintype.card Ω ^ 165 := by
  have h1 := card_poolFail_le Acc 165 7 accFloor h
  rw [hΩ] at h1 ⊢
  exact (Nat.mul_le_mul_right _ h1).trans failNum_L5

/-- **Pool run-out, T.** 151 candidates, 5 masks. -/
theorem pool_runout_T (hΩ : Fintype.card Ω = 2 ^ 130) (Acc : Finset Ω) (h : accFloor ≤ #Acc) :
    #(poolFail Acc 151 5) * 2 ^ 79 ≤ Fintype.card Ω ^ 151 := by
  have h1 := card_poolFail_le Acc 151 5 accFloor h
  rw [hΩ] at h1 ⊢
  exact (Nat.mul_le_mul_right _ h1).trans failNum_T

end PoolBounds

end AkitaFilter

/-! # Restated: `Terminal.lean` -/

open Finset
open scoped Classical

noncomputable section

namespace Chain

/-- A finite probability space. -/
structure FinProb (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ w ω
  sum_one : ∑ ω, w ω = 1

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- Expectation. -/
def E (X : Ω → ℝ) : ℝ := ∑ ω, P.w ω * X ω

/-- Probability of an event. -/
def Pr (A : Ω → Prop) : ℝ := P.E fun ω => if A ω then 1 else 0

lemma E_mono {X Y : Ω → ℝ} (h : ∀ ω, X ω ≤ Y ω) : P.E X ≤ P.E Y :=
  sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (P.nonneg ω)

lemma E_nonneg {X : Ω → ℝ} (h : ∀ ω, 0 ≤ X ω) : 0 ≤ P.E X :=
  sum_nonneg fun ω _ => mul_nonneg (P.nonneg ω) (h ω)

lemma E_const (c : ℝ) : P.E (fun _ => c) = c := by
  simp [E, ← sum_mul, P.sum_one]

lemma E_add (X Y : Ω → ℝ) : P.E (fun ω => X ω + Y ω) = P.E X + P.E Y := by
  simp [E, mul_add, sum_add_distrib]

lemma E_sub (X Y : Ω → ℝ) : P.E (fun ω => X ω - Y ω) = P.E X - P.E Y := by
  simp [E, mul_sub, sum_sub_distrib]

lemma E_const_mul (c : ℝ) (X : Ω → ℝ) : P.E (fun ω => c * X ω) = c * P.E X := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun ω _ => by ring

lemma E_mul_const (c : ℝ) (X : Ω → ℝ) : P.E (fun ω => X ω * c) = P.E X * c := by
  simp only [E, sum_mul]
  exact sum_congr rfl fun ω _ => by ring

lemma E_sum {ι : Type*} [Fintype ι] (X : ι → Ω → ℝ) :
    P.E (fun ω => ∑ i, X i ω) = ∑ i, P.E (X i) := by
  simp only [E, mul_sum]
  exact sum_comm

lemma E_le_of_le {X : Ω → ℝ} {c : ℝ} (h : ∀ ω, X ω ≤ c) : P.E X ≤ c :=
  (P.E_mono h).trans_eq (P.E_const c)

lemma Pr_nonneg (A : Ω → Prop) : 0 ≤ P.Pr A :=
  P.E_nonneg fun ω => by split_ifs <;> norm_num

lemma Pr_le_one (A : Ω → Prop) : P.Pr A ≤ 1 :=
  P.E_le_of_le fun ω => by split_ifs <;> norm_num

lemma Pr_mono {A B : Ω → Prop} (h : ∀ ω, A ω → B ω) : P.Pr A ≤ P.Pr B :=
  P.E_mono fun ω => by
    by_cases hA : A ω
    · simp [hA, h ω hA]
    · simp only [hA, ↓reduceIte]
      split_ifs <;> norm_num

lemma E_one_sub_indicator (A : Ω → Prop) :
    P.E (fun ω => 1 - if A ω then (1 : ℝ) else 0) = 1 - P.Pr A := by
  rw [E_sub, E_const]
  rfl

lemma Pr_not (A : Ω → Prop) : P.Pr (fun ω => ¬ A ω) = 1 - P.Pr A := by
  rw [← E_one_sub_indicator]
  unfold Pr
  congr 1
  funext ω
  by_cases hA : A ω <;> simp [hA]

/-- Finite union bound. -/
theorem Pr_exists_le {ι : Type*} [Fintype ι] (A : ι → Ω → Prop) :
    P.Pr (fun ω => ∃ i, A i ω) ≤ ∑ i, P.Pr (A i) := by
  unfold Pr
  rw [← E_sum]
  refine P.E_mono fun ω => ?_
  have h0 : ∀ i ∈ (univ : Finset ι), (0 : ℝ) ≤ if A i ω then 1 else 0 := fun i _ => by
    split_ifs <;> norm_num
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    calc (1 : ℝ) = if A i ω then 1 else 0 := by simp [hi]
      _ ≤ ∑ j, if A j ω then (1 : ℝ) else 0 := single_le_sum h0 (mem_univ i)
  · exact sum_nonneg h0

theorem Pr_or_le (A B : Ω → Prop) : P.Pr (fun ω => A ω ∨ B ω) ≤ P.Pr A + P.Pr B := by
  unfold Pr
  rw [← E_add]
  refine P.E_mono fun ω => ?_
  by_cases hA : A ω <;> by_cases hB : B ω <;> simp [hA, hB]

/-- Union bound for an event covered by finitely many events with individual bounds. This is the
probability step of completeness-v2.md Lemma 4.4 (`Pr[R_n | 𝒢] ≤ B`, `B` the sum of the rows)
and of the counts `Pr[Pow] ≤ 6,419,200·e^-128`, `Pr[Pre] ≤ M_0·2^-161`. -/
theorem Pr_le_sum_of_cover {ι : Type*} [Fintype ι] (R : Ω → Prop) (Ev : ι → Ω → Prop)
    (b : ι → ℝ) (hcover : ∀ ω, R ω → ∃ i, Ev i ω) (hb : ∀ i, P.Pr (Ev i) ≤ b i) :
    P.Pr R ≤ ∑ i, b i :=
  (P.Pr_mono hcover).trans ((P.Pr_exists_le Ev).trans (sum_le_sum fun i _ => hb i))

theorem Pr_le_card_mul_of_cover {ι : Type*} [Fintype ι] (R : Ω → Prop) (Ev : ι → Ω → Prop)
    (c : ℝ) (hcover : ∀ ω, R ω → ∃ i, Ev i ω) (hc : ∀ i, P.Pr (Ev i) ≤ c) :
    P.Pr R ≤ Fintype.card ι * c := by
  have h := P.Pr_le_sum_of_cover R Ev (fun _ => c) hcover hc
  simpa using h

/-- Identical-until-bad, the step used twice in completeness-final.md Lemma 1.1. -/
theorem abs_Pr_sub_le_bad (A₁ A₂ Bad : Ω → Prop) (h : ∀ ω, ¬ Bad ω → (A₁ ω ↔ A₂ ω)) :
    |P.Pr A₁ - P.Pr A₂| ≤ P.Pr Bad := by
  have h1 : P.Pr A₁ ≤ P.Pr A₂ + P.Pr Bad :=
    (P.Pr_mono fun ω hω => by
      by_cases hb : Bad ω
      · exact Or.inr hb
      · exact Or.inl ((h ω hb).1 hω)).trans (P.Pr_or_le A₂ Bad)
  have h2 : P.Pr A₂ ≤ P.Pr A₁ + P.Pr Bad :=
    (P.Pr_mono fun ω hω => by
      by_cases hb : Bad ω
      · exact Or.inr hb
      · exact Or.inl ((h ω hb).2 hω)).trans (P.Pr_or_le A₁ Bad)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- Markov's inequality, as used for "Markov over the state" (completeness-v2.md 7.4) and for
`Q > 1024 q` (Lemma 5.4 Step 6). -/
theorem markov (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    P.Pr (fun ω => t ≤ X ω) ≤ P.E X / t := by
  have h : P.Pr (fun ω => t ≤ X ω) ≤ P.E (fun ω => X ω * t⁻¹) := P.E_mono fun ω => by
    split_ifs with hω
    · rw [← div_eq_mul_inv, le_div_iff₀ ht]
      linarith
    · exact mul_nonneg (hX ω) (inv_nonneg.2 ht.le)
  rwa [E_mul_const, ← div_eq_mul_inv] at h

/-- One-sided Chebyshev (Cantelli) in the form used in completeness-v2.md Lemma 5.4 Steps 3
and 6: `E X = 0` (here `E X ≤ 0` suffices) and `E X² ≤ V` give `Pr[X ≥ t] ≤ V / (V + t²)`. -/
theorem cantelli (X : Ω → ℝ) {V t : ℝ} (hmean : P.E X ≤ 0) (hsq : P.E (fun ω => X ω ^ 2) ≤ V)
    (ht : 0 < t) : P.Pr (fun ω => t ≤ X ω) ≤ V / (V + t ^ 2) := by
  have hV : 0 ≤ V := (P.E_nonneg fun ω => sq_nonneg (X ω)).trans hsq
  set u : ℝ := V / t with hu
  have hu0 : 0 ≤ u := div_nonneg hV ht.le
  have htu : 0 < t + u := by linarith
  have h1 : P.Pr (fun ω => t ≤ X ω) ≤ P.E (fun ω => (X ω + u) ^ 2 * ((t + u) ^ 2)⁻¹) :=
    P.E_mono fun ω => by
      split_ifs with hω
      · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      · positivity
  have h2 : P.E (fun ω => (X ω + u) ^ 2) ≤ V + u ^ 2 := by
    have hexp : (fun ω => (X ω + u) ^ 2) = fun ω => X ω ^ 2 + (2 * u * X ω + u ^ 2) := by
      funext ω
      ring
    rw [hexp, E_add, E_add, E_const_mul, E_const]
    nlinarith
  have h3 : (V + u ^ 2) * ((t + u) ^ 2)⁻¹ = V / (V + t ^ 2) := by
    rw [hu]
    have hpos : 0 < V + t ^ 2 := by positivity
    field_simp
    ring
  calc P.Pr (fun ω => t ≤ X ω) ≤ P.E (fun ω => (X ω + u) ^ 2) * ((t + u) ^ 2)⁻¹ := by
        rwa [E_mul_const] at h1
    _ ≤ (V + u ^ 2) * ((t + u) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = V / (V + t ^ 2) := h3

/-- The strict form printed in the document, `Pr[X > t] ≤ V / (V + t²)`. -/
theorem cantelli_strict (X : Ω → ℝ) {V t : ℝ} (hmean : P.E X = 0)
    (hsq : P.E (fun ω => X ω ^ 2) ≤ V) (ht : 0 < t) :
    P.Pr (fun ω => t < X ω) ≤ V / (V + t ^ 2) :=
  (P.Pr_mono fun _ h => le_of_lt h).trans (P.cantelli X hmean.le hsq ht)

section Products

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Draw `a` from `P`, then `b` from the kernel `Q a`. -/
def prod (P : FinProb α) (Q : α → FinProb β) : FinProb (α × β) where
  w p := P.w p.1 * (Q p.1).w p.2
  nonneg p := mul_nonneg (P.nonneg p.1) ((Q p.1).nonneg p.2)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum, sum_one]

lemma E_prod (P : FinProb α) (Q : α → FinProb β) (X : α × β → ℝ) :
    (P.prod Q).E X = P.E fun a => (Q a).E fun b => X (a, b) := by
  simp only [E, prod, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma Pr_prod (P : FinProb α) (Q : α → FinProb β) (A : α × β → Prop) :
    (P.prod Q).Pr A = P.E fun a => (Q a).Pr fun b => A (a, b) :=
  E_prod P Q _

lemma E_comm (P : FinProb α) (Q : FinProb β) (X : α → β → ℝ) :
    P.E (fun a => Q.E fun b => X a b) = Q.E fun b => P.E fun a => X a b := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

variable {ι D : Type*} [Fintype ι] [DecidableEq ι] [Fintype D]

/-- Independent coordinates with laws `Q i`. -/
def pi (Q : ι → FinProb D) : FinProb (ι → D) where
  w x := ∏ i, (Q i).w (x i)
  nonneg x := prod_nonneg fun i _ => (Q i).nonneg (x i)
  sum_one := by
    have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset D)) fun i d => (Q i).w d
    simp only [Fintype.piFinset_univ, sum_one, prod_const_one] at h
    exact h.symm

/-- Independent events on independent coordinates multiply. -/
theorem Pr_pi_forall (Q : ι → FinProb D) (A : ι → D → Prop) :
    (pi Q).Pr (fun x => ∀ i, A i (x i)) = ∏ i, (Q i).Pr (A i) := by
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset D))
    fun i d => (Q i).w d * if A i d then (1 : ℝ) else 0
  simp only [Fintype.piFinset_univ] at h
  unfold Pr E
  rw [h]
  refine sum_congr rfl fun x _ => ?_
  simp only [pi, prod_mul_distrib]
  congr 1
  by_cases hall : ∀ i, A i (x i)
  · simp only [hall, ↓reduceIte, implies_true, prod_const_one]
  · simp only [hall, ↓reduceIte]
    obtain ⟨i, hi⟩ := not_forall.1 hall
    exact (prod_eq_zero (mem_univ i) (by simp only [hi, ↓reduceIte])).symm

end Products

end FinProb

open FinProb

section Transfer

variable {G D : Type*} [Fintype G] [Fintype D] {N : ℕ}

/-- The model of completeness-v2.md Lemma 4.2: `g` is the `𝒢`-history, and given `g` the oracle
restrictions `x n` to the disjoint input sets `D_n` are independent with laws `ν n g`. -/
def chainSpace (μ : FinProb G) (ν : Fin N → G → FinProb D) : FinProb (G × (Fin N → D)) :=
  μ.prod fun g => FinProb.pi fun n => ν n g

/-- Product bound: if every chain fails with conditional probability at most `B` for every
`𝒢`-history, all `N` chains fail with probability at most `B ^ N`. -/
theorem Pr_all_chains_fail_le (μ : FinProb G) (ν : Fin N → G → FinProb D)
    (R : Fin N → G → D → Prop) {B : ℝ} (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B) :
    (chainSpace μ ν).Pr (fun p => ∀ n, R n p.1 (p.2 n)) ≤ B ^ N := by
  unfold chainSpace
  rw [Pr_prod]
  refine μ.E_le_of_le fun g => ?_
  rw [Pr_pi_forall (fun n => ν n g) (fun n => R n g)]
  calc ∏ n, (ν n g).Pr (R n g) ≤ ∏ _n : Fin N, B :=
        by
          gcongr with n _
          · exact fun n _ => (ν n g).Pr_nonneg _
          · exact hB n g
    _ = B ^ N := by simp

/-- completeness-v2.md Corollary 4.3 with Lemma 4.1 as the hypothesis `hincl` and Lemma 4.2 as
the shape of the space. `Pow` and `Pre` may read every coordinate. -/
theorem transfer (μ : FinProb G) (ν : Fin N → G → FinProb D)
    (abort Pow Pre : G × (Fin N → D) → Prop) (R : Fin N → G → D → Prop) {B : ℝ}
    (hincl : ∀ p, abort p → Pow p ∨ Pre p ∨ ∀ n, R n p.1 (p.2 n))
    (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B) :
    (chainSpace μ ν).Pr abort
      ≤ (chainSpace μ ν).Pr Pow + (chainSpace μ ν).Pr Pre + B ^ N := by
  have h1 := (chainSpace μ ν).Pr_mono hincl
  have h2 := (chainSpace μ ν).Pr_or_le Pow fun p => Pre p ∨ ∀ n, R n p.1 (p.2 n)
  have h3 := (chainSpace μ ν).Pr_or_le Pre fun p => ∀ n, R n p.1 (p.2 n)
  have h4 := Pr_all_chains_fail_le μ ν R hB
  linarith

/-- Assembly of completeness-final.md Theorem 8.1. `PM` is the model `M` and `chainSpace μ ν` is
`M*`. The hypothesis `hmodel` is Lemma 1.1 with `X = {abort}`. -/
theorem epsilon_bound {ΩM : Type*} [Fintype ΩM] (PM : FinProb ΩM) (abortM : ΩM → Prop)
    (μ : FinProb G) (ν : Fin N → G → FinProb D)
    (abort Pow Pre : G × (Fin N → D) → Prop) (R : Fin N → G → D → Prop)
    {B εpow εpre εsamp εcoll : ℝ}
    (hincl : ∀ p, abort p → Pow p ∨ Pre p ∨ ∀ n, R n p.1 (p.2 n))
    (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B)
    (hpow : (chainSpace μ ν).Pr Pow ≤ εpow)
    (hpre : (chainSpace μ ν).Pr Pre ≤ εpre)
    (hmodel : |PM.Pr abortM - (chainSpace μ ν).Pr abort| ≤ εcoll + εsamp) :
    PM.Pr abortM ≤ B ^ N + εpow + εpre + εsamp + εcoll := by
  have h := transfer μ ν abort Pow Pre R hincl hB
  have h' := (abs_sub_le_iff.1 hmodel).1
  linarith

/-- Theorem 8.1 with the document's constants: 256 chains and `εpre = M₀ · 2^-161`. -/
theorem epsilon_bound_256 {ΩM : Type*} [Fintype ΩM] (PM : FinProb ΩM) (abortM : ΩM → Prop)
    (μ : FinProb G) (ν : Fin 256 → G → FinProb D)
    (abort Pow Pre : G × (Fin 256 → D) → Prop) (R : Fin 256 → G → D → Prop)
    {B εpow εsamp εcoll : ℝ} (M₀ : ℕ)
    (hincl : ∀ p, abort p → Pow p ∨ Pre p ∨ ∀ n, R n p.1 (p.2 n))
    (hB : ∀ n g, (ν n g).Pr (R n g) ≤ B)
    (hpow : (chainSpace μ ν).Pr Pow ≤ εpow)
    (hpre : (chainSpace μ ν).Pr Pre ≤ M₀ * (2 : ℝ)⁻¹ ^ 161)
    (hmodel : |PM.Pr abortM - (chainSpace μ ν).Pr abort| ≤ εcoll + εsamp) :
    PM.Pr abortM ≤ B ^ 256 + εpow + M₀ * (2 : ℝ)⁻¹ ^ 161 + εsamp + εcoll :=
  epsilon_bound PM abortM μ ν abort Pow Pre R hincl hB hpow hpre hmodel

end Transfer
end Chain

namespace OffsetDigit

/-- Half of the base, `h = b / 2`. -/
def half (b : ℕ) : ℤ := (b / 2 : ℕ)

/-- Balanced low digit `((x + h) mod b) - h`. -/
def lowDigit (b : ℕ) (x : ℤ) : ℤ := (x + half b) % b - half b

/-- Top digit, so that `x = lowDigit b x + b * top b x`. -/
def top (b : ℕ) (x : ℤ) : ℤ := (x - lowDigit b x) / b

end OffsetDigit

namespace AkitaOffset

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

/-- PLACEHOLDER (slice M1). The abstract model of the F′ fold chain at C1 under policy P_256 in
the ideal-offset model M\* of `completeness-final.md` Section 1.1. -/
structure FoldChainModel where
  /-- Admitted requests: a legal root witness with the data that `𝒢` fixes. -/
  Request : Type
  /-- The oracle answers outside every root phase. -/
  Pre : Type
  /-- The oracle answers of one root phase: mask words, proof-of-work words, pool candidates,
  offsets and the fallback table, indexed by stage, attempt, site and coordinate. -/
  Phase : Type
  /-- The proof string. -/
  Proof : Type
  [fintypePre : Fintype Pre]
  [fintypePhase : Fintype Phase]
  /-- P_256 as a function of the request and of all answers; `none` is abort. -/
  run : Request → Pre → (Fin 256 → Phase) → Option Proof

attribute [instance] FoldChainModel.fintypePre FoldChainModel.fintypePhase

/-- The per-chain bound of `completeness-final.md` Section 7. -/
def B : ℝ := 0.451487605665

/-- The proof-of-work term of Section 6.4. -/
def epsPow : ℝ := 6419200 * Real.exp (-128)

/-- The capped-sampler term of Lemma 1.1. -/
def epsSamp : ℝ := 91652480 * (99 / 2 ^ 32) ^ 8

/-- The digest-collision term of Lemma 1.1 at the count of Lemma 1.2(c). -/
def epsColl : ℝ := 4465382391808 ^ 2 / 2 ^ 257

/-- **Target of scope S1, abort bound in M\*.** Every answer is uniform and the answers of
different root phases are independent, so the space is the uniform law on a product. -/
def AbortBoundIdeal (M : FoldChainModel) : Prop :=
  ∀ x : M.Request, ∀ [DecidablePred fun ω : M.Pre × (Fin 256 → M.Phase) => M.run x ω.1 ω.2 = none],
    uniformPr (M.Pre × (Fin 256 → M.Phase)) (fun ω => M.run x ω.1 ω.2 = none) ≤ B ^ 256 + epsPow

/-- PLACEHOLDER (slice M2). The same chain with the concrete offset derivation of model M: the
side digest oracle, the offset stream oracle keyed by digests, and the capped sampler. -/
structure DerivedChainModel extends FoldChainModel where
  /-- The answers of the side digest oracle and of the offset oracle that the run reads. -/
  Derive : Type
  [fintypeDerive : Fintype Derive]
  /-- P_256 with offsets derived through the side digest. -/
  runDerived : Request → Pre → Derive → (Fin 256 → Phase) → Option Proof

attribute [instance] DerivedChainModel.fintypeDerive

/-- **Target of scope S1, Theorem 8.1 at C1 with `M_0 = 0`.** -/
def AbortBound (M : DerivedChainModel) : Prop :=
  ∀ x : M.Request,
    ∀ [DecidablePred fun ω : M.Pre × M.Derive × (Fin 256 → M.Phase) =>
      M.runDerived x ω.1 ω.2.1 ω.2.2 = none],
    uniformPr (M.Pre × M.Derive × (Fin 256 → M.Phase))
      (fun ω => M.runDerived x ω.1 ω.2.1 ω.2.2 = none) ≤ B ^ 256 + epsPow + epsSamp + epsColl

/-! ## Uniform probability: tools -/

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A

theorem uniformPr_eq_uPr {α : Type} [Fintype α] (A : α → Prop) [DecidablePred A] :
    uniformPr α A = uPr α A := by
  unfold uPr uniformPr
  congr!

section Tools

variable {α β : Type} [Fintype α] [Fintype β]

theorem uPr_def (A : α → Prop) : uPr α A = (#(univ.filter A) : ℝ) / Fintype.card α := rfl

theorem uPr_mono {A B : α → Prop} (h : ∀ a, A a → B a) : uPr α A ≤ uPr α B := by
  rw [uPr_def, uPr_def]
  have hc : #(univ.filter A) ≤ #(univ.filter B) :=
    card_le_card fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢
      exact h a ha
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

theorem uPr_congr {A B : α → Prop} (h : ∀ a, A a ↔ B a) : uPr α A = uPr α B :=
  le_antisymm (uPr_mono fun a => (h a).1) (uPr_mono fun a => (h a).2)

theorem uPr_nonneg (A : α → Prop) : 0 ≤ uPr α A := by
  rw [uPr_def]
  positivity

theorem uPr_false : uPr α (fun _ => False) = 0 := by
  simp [uPr_def]

theorem uPr_or_le (A B : α → Prop) : uPr α (fun a => A a ∨ B a) ≤ uPr α A + uPr α B := by
  simp only [uPr_def]
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  norm_cast
  refine (card_le_card fun a ha => ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at ha ⊢
  exact ha

theorem uPr_le_add_of_imp {A B C : α → Prop} (h : ∀ a, A a → B a ∨ C a) :
    uPr α A ≤ uPr α B + uPr α C :=
  (uPr_mono h).trans (uPr_or_le B C)

/-- A finite probability space whose weights are all `1 / card` gives the uniform probability. -/
theorem Pr_eq_uPr_of_const (P : Chain.FinProb α) (h : ∀ a, P.w a = 1 / Fintype.card α)
    (A : α → Prop) : P.Pr A = uPr α A := by
  unfold Chain.FinProb.Pr Chain.FinProb.E
  simp only [h, uPr_def]
  rw [← mul_sum, sum_boole, one_div, inv_mul_eq_div]

/-- The uniform law as a `Chain.FinProb`. -/
def unif (α : Type) [Fintype α] [Nonempty α] : Chain.FinProb α where
  w _ := 1 / Fintype.card α
  nonneg _ := by positivity
  sum_one := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, div_self]
    exact_mod_cast Fintype.card_ne_zero

theorem unif_Pr [Nonempty α] (A : α → Prop) : (unif α).Pr A = uPr α A :=
  Pr_eq_uPr_of_const _ (fun _ => rfl) A

/-- The uniform law on `G × (Fin N → D)` is `Chain.chainSpace` of uniform laws. This is the
product shape of completeness-v2.md Lemma 4.2. -/
theorem chainSpace_unif_Pr [Nonempty α] [Nonempty β] (N : ℕ) (A : α × (Fin N → β) → Prop) :
    (Chain.chainSpace (unif α) fun (_ : Fin N) (_ : α) => unif β).Pr A
      = uPr (α × (Fin N → β)) A := by
  refine Pr_eq_uPr_of_const _ (fun p => ?_) A
  simp only [Chain.chainSpace, Chain.FinProb.prod, Chain.FinProb.pi, unif, prod_const, card_univ,
    Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, Nat.cast_mul, Nat.cast_pow]
  rw [one_div_pow, one_div_mul_one_div]

theorem uPr_prod_le [Nonempty α] [Nonempty β] {A : α × β → Prop} {c : ℝ}
    (h : ∀ a, uPr β (fun b => A (a, b)) ≤ c) : uPr (α × β) A ≤ c := by
  have hw : ∀ p, ((unif α).prod fun _ => unif β).w p = 1 / Fintype.card (α × β) := by
    intro p
    simp only [Chain.FinProb.prod, unif, Fintype.card_prod, Nat.cast_mul]
    rw [one_div_mul_one_div]
  rw [← Pr_eq_uPr_of_const _ hw, Chain.FinProb.Pr_prod]
  refine (unif α).E_le_of_le fun a => ?_
  rw [unif_Pr]
  exact h a

theorem uPr_or_bound {A B : α → Prop} {a b : ℝ} (ha : uPr α A ≤ a) (hb : uPr α B ≤ b) :
    uPr α (fun p => A p ∨ B p) ≤ a + b :=
  (uPr_or_le A B).trans (add_le_add ha hb)

/-- Finite union bound. -/
theorem uPr_exists_le [Nonempty α] {ι : Type} [Fintype ι] (A : ι → α → Prop) :
    uPr α (fun a => ∃ i, A i a) ≤ ∑ i, uPr α (A i) := by
  rw [← unif_Pr]
  refine ((unif α).Pr_exists_le A).trans_eq ?_
  simp only [unif_Pr]

/-- A map all of whose fibres have the same positive size. -/
def Bal (f : α → β) : Prop := ∃ c : ℕ, 0 < c ∧ ∀ y, #(univ.filter fun x => f x = y) = c

/-- The image of the uniform law under a balanced map is uniform. -/
theorem Bal.uPr {f : α → β} (hf : Bal f) (A : β → Prop) :
    uPr α (fun x => A (f x)) = uPr β A := by
  obtain ⟨c, hc, h⟩ := hf
  have h1 : Fintype.card α = Fintype.card β * c := by
    have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ) fun x _ => mem_univ _
    simp only [h, sum_const, card_univ, smul_eq_mul] at h0
    exact h0
  have h2 : #(univ.filter fun x => A (f x)) = #(univ.filter A) * c := by
    have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun x => A (f x))
      (t := univ.filter A) fun x hx => by simpa using hx
    rw [h0]
    have h3 : ∀ y ∈ univ.filter A,
        #((univ.filter fun x => A (f x)).filter fun x => f x = y) = c := by
      intro y hy
      rw [← h y]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      constructor
      · exact fun hx => hx.2
      · intro hx
        exact ⟨by rw [hx]; exact hy, hx⟩
    rw [sum_congr rfl h3, sum_const, smul_eq_mul]
  rw [uPr_def, uPr_def, h1, h2]
  push_cast
  exact mul_div_mul_right _ _ (by exact_mod_cast hc.ne')

omit [Fintype β] in
theorem bal_equiv (e : α ≃ β) : Bal e :=
  ⟨1, one_pos, fun y => by
    rw [card_eq_one]
    refine ⟨e.symm y, ?_⟩
    ext x
    simp [Equiv.eq_symm_apply]⟩

omit [Fintype β] in
theorem bal_id : Bal (id : α → α) := bal_equiv (Equiv.refl α)

theorem bal_fst [Nonempty β] : Bal (Prod.fst : α × β → α) :=
  ⟨Fintype.card β, Fintype.card_pos, fun a => by
    have h : (univ.filter fun p : α × β => p.1 = a) = ({a} : Finset α) ×ˢ (univ : Finset β) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [h, card_product, card_singleton, one_mul, card_univ]⟩

theorem bal_snd [Nonempty α] : Bal (Prod.snd : α × β → β) :=
  ⟨Fintype.card α, Fintype.card_pos, fun b => by
    have h : (univ.filter fun p : α × β => p.2 = b) = (univ : Finset α) ×ˢ ({b} : Finset β) := by
      ext ⟨x, y⟩
      simp [eq_comm]
    rw [h, card_product, card_singleton, mul_one, card_univ]⟩

theorem Bal.comp {γ : Type} [Fintype γ] {g : β → γ} {f : α → β} (hg : Bal g) (hf : Bal f) :
    Bal fun x => g (f x) := by
  obtain ⟨cf, hcf, hf⟩ := hf
  obtain ⟨cg, hcg, hg⟩ := hg
  refine ⟨cg * cf, Nat.mul_pos hcg hcf, fun z => ?_⟩
  have h0 := card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun x => g (f x) = z)
    (t := univ.filter fun y => g y = z) fun x hx => by simpa using hx
  rw [h0]
  have h3 : ∀ y ∈ univ.filter (fun y => g y = z),
      #((univ.filter fun x => g (f x) = z).filter fun x => f x = y) = cf := by
    intro y hy
    rw [← hf y]
    congr 1
    ext x
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    constructor
    · exact fun hx => hx.2
    · intro hx
      exact ⟨by rw [hx]; exact hy, hx⟩
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, hg z]

omit [Fintype β] in
theorem Bal.prodMap {α' β' : Type} [Fintype α'] {f : α → β} {g : α' → β'}
    (hf : Bal f) (hg : Bal g) : Bal (Prod.map f g) := by
  obtain ⟨cf, hcf, hf⟩ := hf
  obtain ⟨cg, hcg, hg⟩ := hg
  refine ⟨cf * cg, Nat.mul_pos hcf hcg, fun y => ?_⟩
  rw [← hf y.1, ← hg y.2, ← card_product]
  congr 1
  ext ⟨a, b⟩
  simp [Prod.ext_iff]

end Tools

section PiTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Type} [∀ i, Fintype (W i)]
  [∀ i, Nonempty (W i)]

theorem bal_eval (h : ι) : Bal (fun ω : ∀ i, W i => ω h) :=
  (bal_fst (α := W h) (β := ∀ j : {j // j ≠ h}, W j)).comp (bal_equiv (Equiv.piSplitAt h W))

theorem bal_eval2 (a b : ι) (hab : b ≠ a) : Bal (fun ω : ∀ i, W i => (ω a, ω b)) :=
  (Bal.prodMap (bal_id (α := W a)) (bal_eval (W := fun j : {j // j ≠ a} => W j) ⟨b, hab⟩)).comp
    (bal_equiv (Equiv.piSplitAt a W))

/-- Coordinates in `J` from `ω`, the others from `ω₀`. -/
def merge (J : ι → Prop) (ω ω₀ : ∀ i, W i) : ∀ i, W i := fun i => if J i then ω i else ω₀ i

/-- Conditioning on the coordinates outside `J`: a bound that holds for every value of those
coordinates holds on average. -/
theorem uPr_merge_le (J : ι → Prop) {A : (∀ i, W i) → Prop} {c : ℝ}
    (h : ∀ ω₀, uPr (∀ i, W i) (fun ω => A (merge J ω ω₀)) ≤ c) : uPr (∀ i, W i) A ≤ c := by
  have h1 : uPr ((∀ i, W i) × (∀ i, W i)) (fun p => A (merge J p.2 p.1)) ≤ c :=
    uPr_prod_le (A := fun p => A (merge J p.2 p.1)) fun ω₀ => h ω₀
  let σ : ((∀ i, W i) × (∀ i, W i)) ≃ ((∀ i, W i) × (∀ i, W i)) :=
    Function.Involutive.toPerm (fun p => (merge J p.2 p.1, merge J p.1 p.2)) (by
      intro p
      refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> by_cases hi : J i <;>
        simp [merge, hi])
  have h2 : uPr ((∀ i, W i) × (∀ i, W i)) (fun p => A (merge J p.2 p.1)) = uPr (∀ i, W i) A :=
    ((bal_fst (α := ∀ i, W i) (β := ∀ i, W i)).comp (bal_equiv σ)).uPr A
  rw [← h2]
  exact h1

end PiTools

/-! ## A chain of seven retry stages

`Spec` is the shape of policy P_256 and of the candidate chain of completeness-v2.md Section 4,
with the types and the stage functions as parameters. Everything proved here is deterministic or
is a statement about uniform laws on products. `C1Spec` below instantiates it. -/

/-- The outcome of a part of one root phase. -/
inductive Res (α : Type) : Type
  /-- A proof-of-work search found no counter: P_256 aborts. -/
  | powFail : Res α
  /-- A rejection, an exhausted stage, a zero tensor factor or a field pool failure: P_256 goes
  to the next root phase. -/
  | fail : Res α
  | ok : α → Res α

namespace Res

def bind {α β : Type} : Res α → (α → Res β) → Res β
  | powFail, _ => powFail
  | fail, _ => fail
  | ok a, k => k a

/-- `r` has failed, or `r` and `r'` agree. -/
def Follows {α : Type} (r r' : Res α) : Prop := r = fail ∨ r = r'

theorem Follows.bind {α β : Type} {r r' : Res α} {k k' : α → Res β} (h : Follows r r')
    (hk : ∀ a, Follows (k a) (k' a)) : Follows (r.bind k) (r'.bind k') := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · cases r with
    | powFail => exact Or.inr rfl
    | fail => exact Or.inl rfl
    | ok a => exact hk a

end Res

/-- Attempts `0, 1, ...` in order: a failed proof-of-work search stops everything, a rejected
attempt moves on, and the first admitted attempt is kept. -/
def scan {σ : Type} : (K : ℕ) → (Fin K → Prop) → (Fin K → Option σ) → Res σ
  | 0, _, _ => .fail
  | K + 1, pw, t =>
    if pw 0 then
      match t 0 with
      | some s => .ok s
      | none => scan K (fun k => pw k.succ) (fun k => t k.succ)
    else .powFail

/-- The first admitted attempt, with the proof-of-work searches left out. -/
def firstSome {σ : Type} : (K : ℕ) → (Fin K → Option σ) → Option σ
  | 0, _ => none
  | K + 1, t =>
    match t 0 with
    | some s => some s
    | none => firstSome K (fun k => t k.succ)

theorem scan_ok {σ : Type} : ∀ (K : ℕ) (pw : Fin K → Prop) (t : Fin K → Option σ) (s : σ),
    scan K pw t = .ok s → firstSome K t = some s
  | 0, _, _, _, h => by simp [scan] at h
  | K + 1, pw, t, s, h => by
    unfold scan at h
    unfold firstSome
    by_cases hp : pw 0
    · simp only [hp, ↓reduceIte] at h
      cases ht : t 0 with
      | some s' =>
        rw [ht] at h
        simp only [Res.ok.injEq] at h
        simp [h]
      | none =>
        rw [ht] at h
        exact scan_ok K _ _ s h
    · simp only [hp, ↓reduceIte] at h
      simp at h

theorem scan_fail {σ : Type} : ∀ (K : ℕ) (pw : Fin K → Prop) (t : Fin K → Option σ),
    scan K pw t = .fail → firstSome K t = none
  | 0, _, _, _ => rfl
  | K + 1, pw, t, h => by
    unfold scan at h
    unfold firstSome
    by_cases hp : pw 0
    · simp only [hp, ↓reduceIte] at h
      cases ht : t 0 with
      | some s' =>
        rw [ht] at h
        simp at h
      | none =>
        rw [ht] at h
        exact scan_fail K _ _ h
    · simp only [hp, ↓reduceIte] at h
      simp at h

theorem scan_powFail {σ : Type} : ∀ (K : ℕ) (pw : Fin K → Prop) (t : Fin K → Option σ),
    scan K pw t = .powFail → ∃ k, ¬ pw k
  | 0, _, _, h => by simp [scan] at h
  | K + 1, pw, t, h => by
    unfold scan at h
    by_cases hp : pw 0
    · simp only [hp, ↓reduceIte] at h
      cases ht : t 0 with
      | some s' =>
        rw [ht] at h
        simp at h
      | none =>
        rw [ht] at h
        obtain ⟨k, hk⟩ := scan_powFail K _ _ h
        exact ⟨k.succ, hk⟩
    · exact ⟨0, hp⟩

theorem firstSome_none {σ : Type} : ∀ (K : ℕ) (t : Fin K → Option σ),
    firstSome K t = none → ∀ k, t k = none
  | 0, _, _, k => k.elim0
  | K + 1, t, h, k => by
    unfold firstSome at h
    cases ht : t 0 with
    | some s' =>
      rw [ht] at h
      simp at h
    | none =>
      rw [ht] at h
      refine Fin.cases ht (fun j => ?_) k
      exact firstSome_none K _ h j

theorem firstSome_some {σ : Type} : ∀ (K : ℕ) (t : Fin K → Option σ) (s : σ),
    firstSome K t = some s → ∃ k, t k = some s
  | 0, _, _, h => by simp [firstSome] at h
  | K + 1, t, s, h => by
    unfold firstSome at h
    cases ht : t 0 with
    | some s' =>
      rw [ht] at h
      exact ⟨0, ht.trans h⟩
    | none =>
      rw [ht] at h
      obtain ⟨k, hk⟩ := firstSome_some K _ s h
      exact ⟨k.succ, hk⟩

theorem firstSome_one {σ : Type} (o : Option σ) : firstSome 1 (fun _ => o) = o := by
  cases o <;> rfl

/-- One attempt at index 0 is followed by the scan of all attempts. -/
theorem scan_one_follows {σ : Type} (K : ℕ) (pw : Fin (K + 1) → Prop)
    (t : Fin (K + 1) → Option σ) :
    Res.Follows (scan 1 (fun _ => pw 0) (fun _ => t 0)) (scan (K + 1) pw t) := by
  unfold scan
  by_cases hp : pw 0
  · simp only [hp, ↓reduceIte]
    cases t 0 with
    | some s => exact Or.inr rfl
    | none => exact Or.inl rfl
  · simp only [hp, ↓reduceIte]
    exact Or.inr rfl

/-- P_256 over a list of root phases: abort on a proof-of-work failure, go on after a failed
phase, output the proof of the first completed phase. -/
def runList {α : Type} : List (Res α) → Option α
  | [] => none
  | .powFail :: _ => none
  | .fail :: l => runList l
  | .ok a :: _ => some a

/-- P_256 reaches a root phase in which a proof-of-work search fails. -/
def powHit {α : Type} : List (Res α) → Prop
  | [] => False
  | .powFail :: _ => True
  | .fail :: l => powHit l
  | .ok _ :: _ => False

theorem runList_none {α : Type} : ∀ l : List (Res α),
    runList l = none → powHit l ∨ ∀ r ∈ l, r = .fail
  | [], _ => Or.inr fun _ h => by simp at h
  | .powFail :: _, _ => Or.inl trivial
  | .fail :: l, h => by
    rcases runList_none l h with h1 | h1
    · exact Or.inl h1
    · refine Or.inr fun r hr => ?_
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact h1 r hr
  | .ok a :: _, h => by simp [runList] at h

theorem powHit_mem {α : Type} : ∀ l : List (Res α), powHit l → Res.powFail ∈ l
  | [], h => h.elim
  | .powFail :: _, _ => List.mem_cons_self
  | .fail :: l, h => List.mem_cons_of_mem _ (powHit_mem l h)
  | .ok _ :: _, h => h.elim

/-- The shape of the F′ fold chain: seven stages `h = 0, ..., 6` (L0 to L5 and T). -/
structure Spec where
  /-- Admitted requests, with the data the request fixes. -/
  Req : Type
  /-- Oracle answers outside every root phase. -/
  Pre : Type
  /-- Answers of one root phase that are not attached to a fold attempt: the once-only
  proof-of-work searches and the field challenge messages. -/
  Front : Type
  /-- `St h` is the stage input `S_h`; `St 7` is the kept terminal response. -/
  St : ℕ → Type
  /-- The `Z_q` offsets drawn after stage `h − 1` and before the attempts of stage `h`. -/
  Ph : ℕ → Type
  /-- The proof-of-work answers of one attempt of stage `h`. -/
  Pw : ℕ → Type
  /-- The other answers of one attempt of stage `h`: challenge message and response offset. -/
  At : ℕ → Type
  /-- Stage `h` has `Kx h + 1` attempts. -/
  Kx : ℕ → ℕ
  /-- The candidate chain makes one attempt at stage `h`, at index 0. -/
  one : ℕ → Prop
  init : Req → Pre → Front → St 0
  /-- The once-only sites between stage `h − 1` and the attempts of stage `h`, in order. -/
  block : ℕ → Front → Res Unit
  /-- Some once-only proof-of-work search of the phase fails. -/
  frontPow : Front → Prop
  /-- Some tensor factor of the phase is zero or some field pool of the phase runs out. -/
  frontZF : Front → Prop
  block_pow : ∀ h f, block h f = .powFail → frontPow f
  block_fail : ∀ h f, block h f = .fail → frontZF f
  /-- The search of an attempt finds a counter. -/
  powOK : (h : ℕ) → Pw h → Prop
  /-- The tests of an attempt other than its proof of work, and the next stage input. -/
  step : (h : ℕ) → Req → Pre → Front → St h → Ph h → At h → Option (St (h + 1))
  [fPre : Fintype Pre]
  [nPre : Nonempty Pre]
  [fFront : Fintype Front]
  [nFront : Nonempty Front]
  [fPh : ∀ h, Fintype (Ph h)]
  [nPh : ∀ h, Nonempty (Ph h)]
  [fPw : ∀ h, Fintype (Pw h)]
  [nPw : ∀ h, Nonempty (Pw h)]
  [fAt : ∀ h, Fintype (At h)]
  [nAt : ∀ h, Nonempty (At h)]

attribute [instance] Spec.fPre Spec.nPre Spec.fFront Spec.nFront Spec.fPh Spec.nPh Spec.fPw
  Spec.nPw Spec.fAt Spec.nAt

namespace Spec

variable (M : Spec)

/-- The answers of stage `h` in one root phase: `Φ_h`, then the proof-of-work answers and the
other answers of each attempt. -/
abbrev W (h : ℕ) : Type := M.Ph h × (Fin (M.Kx h + 1) → M.Pw h) × (Fin (M.Kx h + 1) → M.At h)

/-- The stage answers of one root phase. -/
abbrev Om : Type := (h : Fin 7) → M.W h

/-- All answers of one root phase. -/
abbrev Phase : Type := M.Front × M.Om

variable (x : M.Req) (g : M.Pre) (f : M.Front)

/-- The outcome of attempt `k` of stage `h` on input `s`, without its proof of work. -/
def tests (h : ℕ) (s : M.St h) (w : M.W h) (k : Fin (M.Kx h + 1)) : Option (M.St (h + 1)) :=
  M.step h x g f s w.1 (w.2.2 k)

/-- The stage input the candidate chain keeps at stage `h`, proof of work left out. -/
def kept (h : ℕ) (s : M.St h) (w : M.W h) : Option (M.St (h + 1)) :=
  if M.one h then M.tests x g f h s w 0 else firstSome _ (M.tests x g f h s w)

/-- Stage `h` of P_256. -/
def stageP (h : ℕ) (s : M.St h) (w : M.W h) : Res (M.St (h + 1)) :=
  (M.block h f).bind fun _ => scan _ (fun k => M.powOK h (w.2.1 k)) (M.tests x g f h s w)

/-- Stage `h` of the candidate chain. -/
def stageC (h : ℕ) (s : M.St h) (w : M.W h) : Res (M.St (h + 1)) :=
  (M.block h f).bind fun _ =>
    if M.one h then scan 1 (fun _ => M.powOK h (w.2.1 0)) (fun _ => M.tests x g f h s w 0)
    else scan _ (fun k => M.powOK h (w.2.1 k)) (M.tests x g f h s w)

/-- P_256 inside one root phase, through stage `h − 1`. -/
def runP : (h : ℕ) → h ≤ 7 → M.Om → Res (M.St h)
  | 0, _, _ => .ok (M.init x g f)
  | h + 1, hh, ω =>
    (runP h (Nat.le_of_succ_le hh) ω).bind fun s =>
      M.stageP x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩)

/-- The candidate chain through stage `h − 1`. -/
def runC : (h : ℕ) → h ≤ 7 → M.Om → Res (M.St h)
  | 0, _, _ => .ok (M.init x g f)
  | h + 1, hh, ω =>
    (runC h (Nat.le_of_succ_le hh) ω).bind fun s =>
      M.stageC x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩)

/-- The stage input `S_h` of the candidate chain with every proof of work, tensor factor and
field pool left out: `some s` on the event that the chain's tests pass through stage `h − 1`. -/
def reach : (h : ℕ) → h ≤ 7 → M.Om → Option (M.St h)
  | 0, _, _ => some (M.init x g f)
  | h + 1, hh, ω =>
    (reach h (Nat.le_of_succ_le hh) ω).bind fun s =>
      M.kept x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩)

theorem stageC_follows (h : ℕ) (s : M.St h) (w : M.W h) :
    Res.Follows (M.stageC x g f h s w) (M.stageP x g f h s w) := by
  unfold stageC stageP
  refine Res.Follows.bind (Or.inr rfl) fun _ => ?_
  by_cases ho : M.one h
  · simp only [ho, ↓reduceIte]
    exact scan_one_follows (M.Kx h) (fun k => M.powOK h (w.2.1 k)) (M.tests x g f h s w)
  · simp only [ho, ↓reduceIte]
    exact Or.inr rfl

theorem runC_follows : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om),
    Res.Follows (M.runC x g f h hh ω) (M.runP x g f h hh ω)
  | 0, _, _ => Or.inr rfl
  | h + 1, hh, ω => by
    unfold runC runP
    exact Res.Follows.bind (runC_follows h _ ω) fun s => M.stageC_follows x g f h s _

/-- One root phase of P_256. -/
def phaseP (p : M.Phase) : Res (M.St 7) := M.runP x g p.1 7 le_rfl p.2

/-- The candidate chain `chain_n` of completeness-v2.md Section 4 on the answers of its root
phase. `Res.fail` is the event `R_n`: the chain fails with no proof-of-work failure before. -/
def chain (p : M.Phase) : Res (M.St 7) := M.runC x g p.1 7 le_rfl p.2

/-- P_256 with `N` root phases; `none` is abort. -/
def run (N : ℕ) (ω : Fin N → M.Phase) : Option (M.St 7) :=
  runList (List.ofFn fun n => M.phaseP x g (ω n))

/-- The event `Pow`: a proof-of-work search that P_256 performs fails. -/
def Pow (N : ℕ) (ω : Fin N → M.Phase) : Prop :=
  powHit (List.ofFn fun n => M.phaseP x g (ω n))

/-- **completeness-v2.md Lemma 4.1 (inclusion).** If P_256 aborts, a proof-of-work search of
P_256 failed or every candidate chain failed. The event `Pre` is empty in the model: no oracle
answer is read before the root loop except through `Pre`-measurable data (`M_0 = 0`, K5). -/
theorem inclusion (N : ℕ) (ω : Fin N → M.Phase) (h : M.run x g N ω = none) :
    M.Pow x g N ω ∨ ∀ n, M.chain x g (ω n) = .fail := by
  rcases runList_none _ h with h1 | h1
  · exact Or.inl h1
  · refine Or.inr fun n => ?_
    have h2 : M.phaseP x g (ω n) = .fail := h1 _ (List.mem_ofFn.2 ⟨n, rfl⟩)
    rcases M.runC_follows x g (ω n).1 7 le_rfl (ω n).2 with h3 | h3
    · exact h3
    · exact h3.trans h2

/-- Some proof-of-work search coordinate of the phase is a failing search, read or not. -/
def powAny (p : M.Phase) : Prop :=
  M.frontPow p.1 ∨ ∃ (h : Fin 7) (k : Fin (M.Kx h + 1)), ¬ M.powOK h ((p.2 h).2.1 k)

theorem runP_powFail : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om),
    M.runP x g f h hh ω = .powFail → M.powAny (f, ω)
  | 0, _, _, h0 => by simp [runP] at h0
  | h + 1, hh, ω, h0 => by
    unfold runP at h0
    cases hr : M.runP x g f h (Nat.le_of_succ_le hh) ω with
    | powFail => exact runP_powFail h _ ω hr
    | fail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | ok s =>
      rw [hr] at h0
      simp only [Res.bind, stageP] at h0
      cases hb : M.block h f with
      | powFail => exact Or.inl (M.block_pow h f hb)
      | fail =>
        rw [hb] at h0
        simp at h0
      | ok u =>
        rw [hb] at h0
        obtain ⟨k, hk⟩ := scan_powFail _ _ _ h0
        exact Or.inr ⟨⟨h, Nat.lt_of_succ_le hh⟩, k, hk⟩

theorem Pow_powAny (N : ℕ) (ω : Fin N → M.Phase) (h : M.Pow x g N ω) :
    ∃ n, M.powAny (ω n) := by
  obtain ⟨n, hn⟩ := List.mem_ofFn.1 (powHit_mem _ h)
  exact ⟨n, M.runP_powFail x g (ω n).1 7 le_rfl (ω n).2 hn⟩

theorem reach_succ (h : ℕ) (hh : h + 1 ≤ 7) (ω : M.Om) (s' : M.St (h + 1)) :
    M.reach x g f (h + 1) hh ω = some s' ↔
      ∃ s, M.reach x g f h (Nat.le_of_succ_le hh) ω = some s
        ∧ M.kept x g f h s (ω ⟨h, Nat.lt_of_succ_le hh⟩) = some s' := by
  rw [reach]
  cases M.reach x g f h (Nat.le_of_succ_le hh) ω with
  | none => simp
  | some s => simp

/-- `reach h` reads only the stages before `h`. -/
theorem reach_congr : ∀ (h : ℕ) (hh : h ≤ 7) (ω ω' : M.Om),
    (∀ j : Fin 7, j.val < h → ω j = ω' j) → M.reach x g f h hh ω = M.reach x g f h hh ω'
  | 0, _, _, _, _ => rfl
  | h + 1, hh, ω, ω', hω => by
    unfold reach
    rw [reach_congr h _ ω ω' fun j hj => hω j (Nat.lt_succ_of_lt hj),
      hω ⟨h, Nat.lt_of_succ_le hh⟩ (Nat.lt_succ_self h)]

theorem runC_ok : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om) (s : M.St h),
    M.runC x g f h hh ω = .ok s → M.reach x g f h hh ω = some s
  | 0, _, _, s, h0 => by
    simp only [runC, Res.ok.injEq] at h0
    simp [reach, h0]
  | h + 1, hh, ω, s', h0 => by
    unfold runC at h0
    cases hr : M.runC x g f h (Nat.le_of_succ_le hh) ω with
    | powFail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | fail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | ok s =>
      rw [hr] at h0
      simp only [Res.bind, stageC] at h0
      refine (M.reach_succ x g f h hh ω s').2 ⟨s, runC_ok h _ ω s hr, ?_⟩
      cases hb : M.block h f with
      | powFail =>
        rw [hb] at h0
        simp at h0
      | fail =>
        rw [hb] at h0
        simp at h0
      | ok u =>
        rw [hb] at h0
        simp only at h0
        unfold kept
        by_cases ho : M.one h
        · simp only [ho, ↓reduceIte] at h0 ⊢
          have h1 := scan_ok _ _ _ _ h0
          rwa [firstSome_one] at h1
        · simp only [ho, ↓reduceIte] at h0 ⊢
          exact scan_ok _ _ _ _ h0

/-- The chain's tests fail at stage `h`: it holds `S_h` and keeps no attempt. -/
def Fails (p : M.Phase) (h : Fin 7) : Prop :=
  ∃ s, M.reach x g p.1 h h.2.le p.2 = some s ∧ M.kept x g p.1 h s (p.2 h) = none

theorem runC_fail : ∀ (h : ℕ) (hh : h ≤ 7) (ω : M.Om),
    M.runC x g f h hh ω = .fail → M.frontZF f ∨ ∃ j : Fin 7, M.Fails x g (f, ω) j
  | 0, _, _, h0 => by simp [runC] at h0
  | h + 1, hh, ω, h0 => by
    unfold runC at h0
    cases hr : M.runC x g f h (Nat.le_of_succ_le hh) ω with
    | powFail =>
      rw [hr] at h0
      simp [Res.bind] at h0
    | fail => exact runC_fail h _ ω hr
    | ok s =>
      rw [hr] at h0
      simp only [Res.bind, stageC] at h0
      cases hb : M.block h f with
      | powFail =>
        rw [hb] at h0
        simp at h0
      | fail => exact Or.inl (M.block_fail h f hb)
      | ok u =>
        rw [hb] at h0
        simp only at h0
        refine Or.inr ⟨⟨h, Nat.lt_of_succ_le hh⟩, s, M.runC_ok x g f h _ ω s hr, ?_⟩
        unfold kept
        by_cases ho : M.one h
        · simp only [ho, ↓reduceIte] at h0 ⊢
          have h1 := scan_fail _ _ _ h0
          rwa [firstSome_one] at h1
        · simp only [ho, ↓reduceIte] at h0 ⊢
          exact scan_fail _ _ _ h0

/-- **completeness-v2.md Lemma 4.4 (covering), stage form.** A failing chain has a zero tensor
factor or a failed field pool, or its tests fail at one of the seven stages. `C1.cover` refines
the stage events into the rows of the table. -/
theorem cover (p : M.Phase) (h : M.chain x g p = .fail) :
    M.frontZF p.1 ∨ ∃ j : Fin 7, M.Fails x g p j :=
  M.runC_fail x g p.1 7 le_rfl p.2 h

/-- An invariant of the steps holds at every stage input the chain reaches. -/
theorem reach_inv (Inv : (h : ℕ) → M.St h → Prop)
    (hstep : ∀ h s φ a s', M.step h x g f s φ a = some s' → Inv (h + 1) s')
    (h : ℕ) (hh : h + 1 ≤ 7) (ω : M.Om) (s' : M.St (h + 1))
    (hr : M.reach x g f (h + 1) hh ω = some s') : Inv (h + 1) s' := by
  obtain ⟨s, -, hk⟩ := (M.reach_succ x g f h hh ω s').1 hr
  unfold kept at hk
  by_cases ho : M.one h
  · simp only [ho, ↓reduceIte] at hk
    exact hstep h s _ _ s' hk
  · simp only [ho, ↓reduceIte] at hk
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ hk
    exact hstep h s _ _ s' hk

theorem kept_one (h : ℕ) (s : M.St h) (w : M.W h) (ho : M.one h) :
    M.kept x g f h s w = M.step h x g f s w.1 (w.2.2 0) := by
  simp only [kept, tests, ho, ↓reduceIte]

theorem kept_all (h : ℕ) (s : M.St h) (w : M.W h) (ho : ¬ M.one h) :
    M.kept x g f h s w = firstSome _ fun k => M.step h x g f s w.1 (w.2.2 k) := by
  simp only [kept, ho, ↓reduceIte]
  rfl

theorem bal_att0 (h : ℕ) : Bal (fun w : M.W h => w.2.2 0) :=
  (bal_eval (W := fun _ : Fin (M.Kx h + 1) => M.At h) 0).comp (bal_snd.comp bal_snd)

theorem bal_phi_att0 (h : ℕ) : Bal (fun w : M.W h => (w.1, w.2.2 0)) :=
  Bal.prodMap bal_id ((bal_eval (W := fun _ : Fin (M.Kx h + 1) => M.At h) 0).comp bal_snd)

theorem bal_phi_atts (h : ℕ) : Bal (fun w : M.W h => (w.1, w.2.2)) :=
  Bal.prodMap bal_id bal_snd

theorem bal_atts (h : ℕ) : Bal (fun w : M.W h => w.2.2) :=
  bal_snd.comp bal_snd

/-! ### Row bounds on a stage lift to the phase -/

/-- The chain reaches stage `h` with a good input `s`, and the answers of stage `h` are bad. -/
def Ev1 (h : Fin 7) (Good : M.St h → Prop) (Bad : M.Front → M.St h → M.W h → Prop)
    (p : M.Phase) : Prop :=
  ∃ s, M.reach x g p.1 h h.2.le p.2 = some s ∧ Good s ∧ Bad p.1 s (p.2 h)

/-- The same for the answers of two stages. -/
def Ev2 (a b : Fin 7) (Good : M.St a → Prop) (Bad : M.Front → M.St a → M.W a → M.W b → Prop)
    (p : M.Phase) : Prop :=
  ∃ s, M.reach x g p.1 a a.2.le p.2 = some s ∧ Good s ∧ Bad p.1 s (p.2 a) (p.2 b)

/-- A bound that holds for the answers of stage `h`, for every front and every good stage input,
holds for the event "the chain reaches stage `h` with a good input and the stage answers are
bad". This is freshness: the answers of stage `h` are independent of everything `S_h` reads. -/
theorem lift_one (h : Fin 7) (Good : M.St h → Prop)
    (Bad : M.Front → M.St h → M.W h → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ f s, Good s → uPr (M.W h) (Bad f s) ≤ c) :
    uPr M.Phase (M.Ev1 x g h Good Bad) ≤ c := by
  unfold Ev1
  refine uPr_prod_le fun f => ?_
  refine uPr_merge_le (fun j => j = h) fun ω₀ => ?_
  have hreach : ∀ ω : M.Om, M.reach x g f h h.2.le (merge (fun j => j = h) ω ω₀)
      = M.reach x g f h h.2.le ω₀ := fun ω =>
    M.reach_congr x g f h _ _ _ fun j hj => by
      have hne : j ≠ h := fun e => by
        rw [e] at hj
        exact lt_irrefl _ hj
      simp [merge, hne]
  have hcoord : ∀ ω : M.Om, merge (fun j => j = h) ω ω₀ h = ω h := fun ω => by simp [merge]
  cases hr : M.reach x g f h h.2.le ω₀ with
  | none =>
    refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
    obtain ⟨s, hs, -⟩ := hω
    rw [hreach ω, hr] at hs
    simp at hs
  | some s₀ =>
    by_cases hg : Good s₀
    · refine (uPr_mono (B := fun ω : M.Om => Bad f s₀ (ω h)) fun ω hω => ?_).trans ?_
      · obtain ⟨s, hs, -, hb⟩ := hω
        rw [hreach ω, hr] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        have hb' : Bad f s₀ (merge (fun j => j = h) ω ω₀ h) := hb
        rwa [hcoord ω] at hb'
      · rw [(bal_eval (W := fun j : Fin 7 => M.W j) h).uPr (Bad f s₀)]
        exact hrow f s₀ hg
    · refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
      obtain ⟨s, hs, hgs, -⟩ := hω
      rw [hreach ω, hr] at hs
      simp only [Option.some.injEq] at hs
      exact hg (hs ▸ hgs)

/-- The same for an event of two stages `a < b`. -/
theorem lift_two (a b : Fin 7) (hab : a < b) (Good : M.St a → Prop)
    (Bad : M.Front → M.St a → M.W a → M.W b → Prop) {c : ℝ} (hc : 0 ≤ c)
    (hrow : ∀ f s, Good s → uPr (M.W a × M.W b) (fun w => Bad f s w.1 w.2) ≤ c) :
    uPr M.Phase (M.Ev2 x g a b Good Bad) ≤ c := by
  unfold Ev2
  refine uPr_prod_le fun f => ?_
  refine uPr_merge_le (fun j => j = a ∨ j = b) fun ω₀ => ?_
  have hreach : ∀ ω : M.Om, M.reach x g f a a.2.le (merge (fun j => j = a ∨ j = b) ω ω₀)
      = M.reach x g f a a.2.le ω₀ := fun ω =>
    M.reach_congr x g f a _ _ _ fun j hj => by
      have hne : ¬ (j = a ∨ j = b) := by
        rintro (e | e)
        · rw [e] at hj
          exact lt_irrefl _ hj
        · rw [e] at hj
          exact lt_asymm hj hab
      simp [merge, hne]
  have hca : ∀ ω : M.Om, merge (fun j => j = a ∨ j = b) ω ω₀ a = ω a := fun ω => by simp [merge]
  have hcb : ∀ ω : M.Om, merge (fun j => j = a ∨ j = b) ω ω₀ b = ω b := fun ω => by simp [merge]
  cases hr : M.reach x g f a a.2.le ω₀ with
  | none =>
    refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
    obtain ⟨s, hs, -⟩ := hω
    rw [hreach ω, hr] at hs
    simp at hs
  | some s₀ =>
    by_cases hg : Good s₀
    · refine (uPr_mono (B := fun ω : M.Om => Bad f s₀ (ω a) (ω b)) fun ω hω => ?_).trans ?_
      · obtain ⟨s, hs, -, hb⟩ := hω
        rw [hreach ω, hr] at hs
        simp only [Option.some.injEq] at hs
        subst hs
        have hb' : Bad f s₀ (merge (fun j => j = a ∨ j = b) ω ω₀ a)
            (merge (fun j => j = a ∨ j = b) ω ω₀ b) := hb
        rwa [hca ω, hcb ω] at hb'
      · rw [(bal_eval2 (W := fun j : Fin 7 => M.W j) a b (ne_of_gt hab)).uPr
          (fun w => Bad f s₀ w.1 w.2)]
        exact hrow f s₀ hg
    · refine (uPr_mono (B := fun _ => False) fun ω hω => ?_).trans (uPr_false.le.trans hc)
      obtain ⟨s, hs, hgs, -⟩ := hω
      rw [hreach ω, hr] at hs
      simp only [Option.some.injEq] at hs
      exact hg (hs ▸ hgs)

/-- **Transfer (completeness-v2.md Corollary 4.3 on the product space).** The probability space
is the uniform law on `Pre × (Fin N → Phase)`: one coordinate block per root phase, which is
Lemma 4.2. If every chain fails with probability at most `Bv` for every request and every value
of `Pre`, and a phase holds a failing proof-of-work search with probability at most `e`, then
P_256 aborts with probability at most `Bv ^ N + N * e`. -/
theorem abort_le (N : ℕ) {Bv e : ℝ}
    (hB : ∀ g, uPr M.Phase (fun p => M.chain x g p = .fail) ≤ Bv)
    (he : uPr M.Phase M.powAny ≤ e) :
    uPr (M.Pre × (Fin N → M.Phase)) (fun ω => M.run x ω.1 N ω.2 = none) ≤ Bv ^ N + N * e := by
  rw [← chainSpace_unif_Pr]
  have ht := Chain.transfer (unif M.Pre) (fun (_ : Fin N) (_ : M.Pre) => unif M.Phase)
    (fun ω => M.run x ω.1 N ω.2 = none) (fun ω => ∃ n, M.powAny (ω.2 n)) (fun _ => False)
    (fun _ g p => M.chain x g p = .fail) (B := Bv)
    (fun ω hω => by
      rcases M.inclusion x ω.1 N ω.2 hω with h1 | h1
      · exact Or.inl (M.Pow_powAny x ω.1 N ω.2 h1)
      · exact Or.inr (Or.inr h1))
    (fun _ g => by
      rw [unif_Pr]
      exact hB g)
  have hpow : (Chain.chainSpace (unif M.Pre) fun (_ : Fin N) (_ : M.Pre) => unif M.Phase).Pr
      (fun ω => ∃ n, M.powAny (ω.2 n)) ≤ N * e := by
    refine (Chain.FinProb.Pr_exists_le _ _).trans ?_
    have h1 : ∀ n : Fin N,
        (Chain.chainSpace (unif M.Pre) fun (_ : Fin N) (_ : M.Pre) => unif M.Phase).Pr
          (fun ω => M.powAny (ω.2 n)) ≤ e := by
      intro n
      rw [chainSpace_unif_Pr,
        ((bal_eval (W := fun _ : Fin N => M.Phase) n).comp
          (bal_snd (α := M.Pre) (β := Fin N → M.Phase))).uPr M.powAny]
      exact he
    calc ∑ n : Fin N, _ ≤ ∑ _n : Fin N, e := sum_le_sum fun n _ => h1 n
      _ = N * e := by simp
  have hfalse : (Chain.chainSpace (unif M.Pre) fun (_ : Fin N) (_ : M.Pre) => unif M.Phase).Pr
      (fun _ => False) = 0 := by
    rw [chainSpace_unif_Pr]
    exact uPr_false
  linarith

/-- **Independence (completeness-v2.md Lemma 4.2 and Corollary 4.3), in the form of
`Chain.Pr_all_chains_fail_le`.** On the uniform law of `Pre × (Fin N → Phase)`, if one chain
fails with probability at most `Bv` for every value of `Pre`, all `N` chains fail with
probability at most `Bv ^ N`. -/
theorem all_fail_le (N : ℕ) {Bv : ℝ}
    (hB : ∀ g, uPr M.Phase (fun p => M.chain x g p = .fail) ≤ Bv) :
    uPr (M.Pre × (Fin N → M.Phase)) (fun ω => ∀ n, M.chain x ω.1 (ω.2 n) = .fail) ≤ Bv ^ N := by
  rw [← chainSpace_unif_Pr]
  exact Chain.Pr_all_chains_fail_le (unif M.Pre) (fun (_ : Fin N) (_ : M.Pre) => unif M.Phase)
    (fun _ g p => M.chain x g p = .fail) (fun _ g => by
      rw [unif_Pr]
      exact hB g)

/-- A phase holds a failing proof-of-work search with probability at most the sum over its
searches. -/
theorem powAny_le {eF e : ℝ} (hF : uPr M.Front M.frontPow ≤ eF)
    (hS : ∀ h : Fin 7, uPr (M.Pw h) (fun a => ¬ M.powOK h a) ≤ e) :
    uPr M.Phase M.powAny ≤ eF + ∑ h : Fin 7, ∑ _k : Fin (M.Kx h + 1), e := by
  unfold powAny
  refine uPr_or_bound ?_ ?_
  · rw [(bal_fst (α := M.Front) (β := M.Om)).uPr M.frontPow]
    exact hF
  · refine (uPr_exists_le _).trans (sum_le_sum fun h _ => ?_)
    refine (uPr_exists_le _).trans (sum_le_sum fun k _ => ?_)
    rw [((bal_eval (W := fun _ : Fin (M.Kx h + 1) => M.Pw h) k).comp
      ((bal_fst (α := Fin (M.Kx h + 1) → M.Pw h) (β := Fin (M.Kx h + 1) → M.At h)).comp
        ((bal_snd (α := M.Ph h)).comp
          ((bal_eval (W := fun j : Fin 7 => M.W j) h).comp
            (bal_snd (α := M.Front) (β := M.Om)))))).uPr (fun a => ¬ M.powOK h a)]
    exact hS h

end Spec

/-! ## The model at configuration C1

Sources: `offset/completeness-final.md` Sections 1.1 (model M\*), 1.2 (K1, K3, K4), 2.3
(Definition A), 2.4 (P_256), 2.5 (C1) and 4 (L1 to L17); `offset/swarm/s12-codec-plan/plan_C1.log`
for the once-only sites; `offset/soundness/cost.log` for the offset site lengths. -/

namespace C1

open OffsetDigit

/-- `q = 2^32 − 99`. -/
def q : ℕ := 4294967197

theorem q_eq : q = 2 ^ 32 - 99 := by norm_num [q]

instance : NeZero q := ⟨by norm_num [q]⟩

abbrev Zq : Type := ZMod q

instance instNonemptyFinTwoPow (n : ℕ) : Nonempty (Fin (2 ^ n)) := ⟨⟨0, Nat.two_pow_pos n⟩⟩

/-! ### Digits (L4, L5, L6) -/

/-- Digit `i` of the balanced base-`b` decomposition of depth `δ`. The digits below the last are
balanced low digits; the last is the remaining carry, with no bound (the extended decomposition
of completeness.md Lemma 6.4). -/
def digit (b δ : ℕ) (x : ℤ) (i : ℕ) : ℤ :=
  if i + 1 < δ then lowDigit b ((top b)^[i] x) else (top b)^[δ - 1] x

/-- L6: the integer that represents a field element before decomposition, `x` if `x ≤ T` and
`x − q` otherwise, with `T = min(T_δ, ⌊q/2⌋)` and `T_δ = Σ_{i<δ} (b/2 − 1) b^i`. -/
def fieldRep (b δ : ℕ) (v : Zq) : ℤ :=
  if (v.val : ℤ) ≤ min (∑ i ∈ range δ, (half b - 1) * (b : ℤ) ^ i) ((q / 2 : ℕ) : ℤ) then v.val
  else (v.val : ℤ) - q

/-! ### Packing (L2, L3) -/

/-- The coefficient of logical digit `4t + j` in committed coordinate `p`
(`pack_tensor_base_lift_i8_digits`, mirrored by `offset/range/gen_inputs.py` `pack`). -/
def packCoef (t j p : ℕ) : ℤ :=
  if t < 16 then
    if j = 0 then (if p = t then 1 else 0)
    else (if p = t + 16 * j then 1 else 0) - (if p = t + 128 - 16 * j then 1 else 0)
  else
    if j = 0 then (if p = t + 48 then 1 else 0)
    else (if p = t + 48 + 16 * j then 1 else 0) + (if p = t + 48 - 16 * j then 1 else 0)

/-- L2: committed cell = pack(logical cell). -/
def pack (l : Fin 128 → ℤ) (p : Fin 128) : ℤ :=
  ∑ t : Fin 32, ∑ j : Fin 4,
    packCoef t j p * l ⟨4 * t.val + j.val, by have h1 := t.isLt; have h2 := j.isLt; omega⟩

/-- Logical weights: `PᵀP = diag(w)`. -/
def wLog (j : ℕ) : ℤ := if j % 4 = 0 then 1 else 2

/-- Physical weights: `PPᵀ = diag(ω)`. -/
def wPhys (x : ℕ) : ℤ := if x < 16 ∨ (64 ≤ x ∧ x < 80) then 1 else 2

/-- L3: the overlap constant `A_j = Σ_k w_k ω_{k−j} = 392` for all 128 shifts. -/
theorem overlap_392 :
    ∀ j : Fin 128, ∑ k : Fin 128, wLog k.val * wPhys ((k.val + 128 - j.val) % 128) = 392 := by
  decide +kernel

/-! ### Ring arithmetic and masks (L1, L11, L15 to L17) -/

/-- The product in `ℤ[X]/(X^d + 1)`. The model tests the integer response; every honest
coordinate has magnitude below `q/2`. -/
def negMul {d : ℕ} (c s : Fin d → ℤ) (k : Fin d) : ℤ :=
  ∑ i : Fin d, ∑ j : Fin d,
    if (i.val + j.val) % d = k.val then (if i.val + j.val < d then c i * s j else -(c i * s j))
    else 0

/-- The subring embedding `X ↦ X^stride` into dimension `d`. -/
def embed (m stride d : ℕ) (a : Fin m → ℤ) (i : Fin d) : ℤ :=
  if h : i.val % stride = 0 ∧ i.val / stride < m then a ⟨i.val / stride, h.2⟩ else 0

/-- The `m`-subsets of `Fin n` in the colexicographic order. -/
def colexSets (n m : ℕ) : Finset (Colex (Finset (Fin n))) :=
  (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding

/-- The subset of colexicographic rank `r`; empty when `r` is out of range. -/
def colexSet (n m r : ℕ) : Finset (Fin n) :=
  if h : r < #(colexSets n m) then ofColex ((colexSets n m).orderEmbOfFin rfl ⟨r, h⟩)
  else ∅

/-- A signed set: the sign of the `t`-th smallest position is bit `t` of `signs`. -/
def signedMask {n : ℕ} (S : Finset (Fin n)) (signs : ℕ) (i : Fin n) : ℤ :=
  if i ∈ S then (if signs.testBit #(S.filter (· < i)) then -1 else 1) else 0

/-- L11: a candidate of the 31-of-128 family. Its low 31 bits are the signs and the other bits
are the colexicographic rank of the support. -/
def mask31 (cand : ℕ) : Fin 128 → ℤ :=
  signedMask (colexSet 128 31 (cand / 2 ^ 31)) (cand % 2 ^ 31)

/-- The rank of a candidate is the rank of a support. -/
def inRange31 (cand : ℕ) : Prop := cand / 2 ^ 31 < #(colexSets 128 31)

/-- The value of a candidate mask at odd 256th root of unity number `k`. -/
def evalOdd (c : Fin 128 → ℤ) (k : Fin 128) : ℂ :=
  ∑ j : Fin 128, (c j : ℂ) * Complex.exp (Real.pi * Complex.I * ((2 * k.val + 1) * j.val : ℕ) / 128)

/-- The inner level set `I = {ρ(c) < 13 − 351·2^-48}` of `admissionlaw/orbit.md`. -/
def Inner (c : Fin 128 → ℤ) : Prop := ∀ k, ‖evalOdd c k‖ < 13 - 351 / 2 ^ 48

/-- The outer level set `O = {ρ(c) ≤ 13}`. -/
def Outer (c : Fin 128 → ℤ) : Prop := ∀ k, ‖evalOdd c k‖ ≤ 13

/-- The operator-norm filter of L4, L5 and T: any acceptance set between the two level sets.
The code's integer filter is one such set (trust boundary, PLAN.md Section 1.3). -/
structure Filter where
  acc : (Fin 128 → ℤ) → Prop
  inner : ∀ c, Inner c → acc c
  outer : ∀ c, acc c → Outer c

/-- L11 at L4, L5 and T: the masks are the first `W` accepted candidates of the pool, in order;
`none` when the pool runs out (A2). -/
def poolMasks (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    Option (Fin W → Fin 128 → ℤ) :=
  if h : W ≤ ((List.ofFn pool).filter fun c => inRange31 c.val ∧ F.acc (mask31 c.val)).length then
    some fun r => mask31
      (((List.ofFn pool).filter fun c => inRange31 c.val ∧ F.acc (mask31 c.val))[r.val]'
        (lt_of_lt_of_le r.2 h)).val
  else none

/-- L15, L17: the supports of an L0 candidate, 31 positions of weight 1 and 10 of weight 2 among
the 64 of the challenge subring. The notes do not fix the map from the 87-bit rank to the
supports, and ρ_0 is claimed for every such map, so it is a parameter. -/
structure L0Unrank where
  ones : ℕ → Finset (Fin 64)
  twos : ℕ → Finset (Fin 64)
  card_ones : ∀ r, #(ones r) = 31
  card_twos : ∀ r, #(twos r) = 10
  disj : ∀ r, Disjoint (ones r) (twos r)

/-- An L0 candidate: the low 41 bits are the signs, the other 87 bits are the rank. -/
def mask0 (U : L0Unrank) (cand : ℕ) (i : Fin 64) : ℤ :=
  if i ∈ U.ones (cand / 2 ^ 41) then
    signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i
  else if i ∈ U.twos (cand / 2 ^ 41) then
    2 * signedMask (U.ones (cand / 2 ^ 41) ∪ U.twos (cand / 2 ^ 41)) (cand % 2 ^ 41) i
  else 0

/-! ### Stage inputs (L7 to L10, L13) -/

/-- The root witness: 1,024 blocks of 2,560 ring elements of dimension 2,048, each coefficient a
base-2^7 digit `val − 64 ∈ [−64, 63]`. -/
abbrev S0 : Type := Fin 1024 → Fin 2560 → Fin 2048 → Fin 128

/-- `S_1`: 110 blocks of 256 ring elements of dimension 2,048, digits `val − 4 ∈ [−4, 3]`. -/
abbrev S1 : Type := Fin 110 → Fin 256 → Fin 2048 → Fin 8

/-- `S_2`, logical cells: 30 blocks of 1,024 cells of 128 digits `val − 8 ∈ [−8, 7]`. Every
value of this type is a legal `S_2`. -/
abbrev S2 : Type := Fin 30 → Fin 1024 → Fin 128 → Fin 16

/-- The values a stage input from `S_3` on holds: `nR` response ring elements (the tested value
`y = z + o`), `nF` field ring elements and `nB` field scalars with binary digits. -/
structure Wit (nR nF nB : ℕ) where
  y : Fin nR → Fin 128 → ℤ
  fld : Fin nF → Fin 128 → Zq
  bin : Fin nB → Zq

/-- The stage inputs. `St 7` is the kept terminal response. -/
def St : ℕ → Type
  | 0 => S0
  | 1 => S1
  | 2 => S2
  | 3 => Wit 1024 (30 + 300) (384 + 384)
  | 4 => Wit 512 (12 + 96) (384 + 384)
  | 5 => Wit 256 (8 + 56) (0 + 0)
  | 6 => Wit 128 (7 + 56) (0 + 0)
  | _ => Fin 128 → Fin 128 → ℤ

/-- Response base and depth, field (opening) base and depth of a stage input. -/
structure Lay where
  br : ℕ
  dr : ℕ
  bf : ℕ
  df : ℕ

/-- `S_3`: three base-16 digits of `y_2`, eight base-16 field digits. -/
def lay3 : Lay := ⟨16, 3, 16, 8⟩

/-- `S_4`: two base-32 digits of `y_3`, seven base-32 field digits. -/
def lay4 : Lay := ⟨32, 2, 32, 7⟩

/-- `S_5` and `S_T`: two base-64 response digits, six base-64 field digits. -/
def lay5 : Lay := ⟨64, 2, 64, 6⟩

/-- L4, L5, L7 to L10: logical cell `n` of a stage input. Response element `m` fills cells
`m·dr + d` with its digit `d`; then field element `f` fills `df` cells with its digits; then
`nBc` binary cells; then zero cells. `bl` says which bit of which scalar a binary cell
coefficient holds. -/
def cells (L : Lay) {nR nF nB nBc : ℕ} (bl : Fin nBc × Fin 128 → Fin nB × Fin 32)
    (S : Wit nR nF nB) (n : ℕ) (j : Fin 128) : ℤ :=
  if h : n < nR * L.dr then
    digit L.br L.dr (S.y ⟨n / L.dr, Nat.div_lt_of_lt_mul (Nat.mul_comm nR L.dr ▸ h)⟩ j) (n % L.dr)
  else if h2 : n - nR * L.dr < nF * L.df then
    digit L.bf L.df (fieldRep L.bf L.df
      (S.fld ⟨(n - nR * L.dr) / L.df, Nat.div_lt_of_lt_mul (Nat.mul_comm nF L.df ▸ h2)⟩ j))
      ((n - nR * L.dr) % L.df)
  else if h3 : n - nR * L.dr - nF * L.df < nBc then
    digit 2 32 (fieldRep 2 32 (S.bin (bl (⟨n - nR * L.dr - nF * L.df, h3⟩, j)).1))
      (bl (⟨n - nR * L.dr - nF * L.df, h3⟩, j)).2.val
  else 0

/-- No binary cells (`S_5`, `S_T`). -/
def noBin : Fin 0 × Fin 128 → Fin (0 + 0) × Fin 32 := fun p => p.1.elim0

/-- L1: the fold `z[p] = Σ_r c_r · pack(S[r·P + p])` in `ℤ[X]/(X^128 + 1)`. -/
def foldZ {R P : ℕ} (masks : Fin R → Fin 128 → ℤ) (c : ℕ → Fin 128 → ℤ) (p : Fin P) :
    Fin 128 → ℤ :=
  fun k => ∑ r : Fin R, negMul (masks r) (pack (c (r.val * P + p.val))) k

/-- The physical energy `E(S) = Σ ‖pack(cell)‖²` of the first `n` cells. -/
def energy (n : ℕ) (c : ℕ → Fin 128 → ℤ) : ℝ :=
  ((∑ m ∈ range n, ∑ j : Fin 128, pack (c m) j ^ 2 : ℤ) : ℝ)

def normSq {P : ℕ} (z : Fin P → Fin 128 → ℤ) : ℤ := ∑ p, ∑ k, z p k ^ 2

/-- (A3): every coordinate of the tested value lies in the admitted interval. -/
def InRange {P d : ℕ} (lo hi : ℤ) (y : Fin P → Fin d → ℤ) : Prop :=
  ∀ p k, lo ≤ y p k ∧ y p k ≤ hi

/-! ### Oracle answers -/

/-- The answers of one proof-of-work search at target `g` (K3): the 8 check bytes of each of
the `2^(g+7)` counters. -/
abbrev Search (g : ℕ) : Type := Fin (2 ^ (g + 7)) → Fin (2 ^ 64)

/-- (A1): some counter has its low `g` bits zero. -/
def searchOK (g : ℕ) (a : Search g) : Prop := ∃ c, (a c).val % 2 ^ g = 0

/-- K1: the number of four-byte candidates squeezed for a field message of `len` elements,
`4·len + k` rounded up to whole 8-byte words, with `k` least such that
`(k + 1)(25 − ⌈log2(4·len + k)⌉) ≥ 161`. -/
def poolCands (len : ℕ) : ℕ :=
  (4 * len + ((List.range 64).find? fun k => 161 ≤ (k + 1) * (25 - Nat.clog 2 (4 * len + k))).getD 0)
    + (4 * len + ((List.range 64).find? fun k => 161 ≤ (k + 1) * (25 - Nat.clog 2 (4 * len + k))).getD 0) % 2

/-- The candidates of one field challenge message. -/
abbrev PoolAns (len : ℕ) : Type := Fin (poolCands len) → Fin (2 ^ 32)

/-- The field pool does not run out: at least `4·len` candidates are below `q`. -/
def poolOK (len : ℕ) (a : PoolAns len) : Prop := 4 * len ≤ #(univ.filter fun i => (a i).val < q)

/-- Coordinate `c` of element `j` of a field message: accepted candidate number `4j + c`. -/
def poolElt (len : ℕ) (a : PoolAns len) (j : ℕ) (c : Fin 4) : Zq :=
  ((((List.ofFn a).filter fun w => w.val < q).getD (4 * j + c.val) 0).val : Zq)

/-- The once-only sites between fold `h − 1` and the attempts of fold `h`, in order, as runs
(target `g`, field message length, repetitions). Read from `plan_C1.log` and the logged
30-variable run `events_nv30_first0.log`: 498 sites, none before fold 0 (K5) and none after the
terminal fold. Each site is one proof-of-work search followed by one field message (K2). -/
def siteRuns : ℕ → List (ℕ × ℕ × ℕ)
  | 1 => [(12, 1, 1), (5, 26, 1), (3, 4, 1), (3, 1, 26), (1, 1, 2), (2, 1, 26)]
  | 2 => [(12, 1, 1), (5, 22, 1), (3, 4, 1), (2, 1, 22), (1, 1, 1), (3, 1, 22), (1, 1, 2),
      (2, 1, 22), (2, 2, 1), (2, 1, 20)]
  | 3 => [(8, 1, 1), (5, 20, 1), (3, 5, 1), (2, 1, 20), (1, 1, 1), (3, 1, 20), (1, 1, 2),
      (2, 1, 20), (2, 2, 1), (2, 1, 18)]
  | 4 => [(8, 1, 1), (5, 18, 1), (3, 5, 1), (3, 1, 18), (2, 1, 1), (3, 1, 18), (1, 1, 2),
      (2, 1, 18), (2, 2, 1), (2, 1, 16)]
  | 5 => [(8, 1, 1), (5, 17, 1), (3, 4, 1), (2, 1, 17), (1, 1, 1), (3, 1, 18), (5, 1, 1),
      (1, 1, 1), (3, 1, 17), (2, 1, 1), (1, 1, 1), (2, 1, 17), (2, 2, 1), (2, 1, 15)]
  | 6 => [(8, 1, 1), (5, 17, 1), (3, 4, 1), (2, 1, 17), (1, 1, 1), (3, 1, 18), (4, 1, 1),
      (1, 1, 1), (3, 1, 17), (2, 1, 1), (1, 1, 1), (2, 1, 17), (2, 2, 1), (2, 1, 15)]
  | _ => []

/-- The sites of block `h` as (target, message length). -/
def sites (h : ℕ) : List (ℕ × ℕ) :=
  (siteRuns h).flatMap fun r => List.replicate r.2.2 (r.1, r.2.1)

theorem sites_total : ∑ h : Fin 7, (sites h.val).length = 498 := by decide

/-- The trailing sites of block `h` that belong to the extension opening reduction of the
evaluation-trace receiver, fold `h` (folds 2 to 5 and T). Their messages carry
22, 20, 18, 17 and 17 challenge elements. -/
def eorSites : ℕ → ℕ
  | 2 => 21
  | 3 => 19
  | 4 => 17
  | 5 => 16
  | 6 => 16
  | _ => 0

/-- The answers of one root phase outside the fold attempts: for each once-only site its
proof-of-work answers and its field message candidates. -/
abbrev Front : Type :=
  (h : Fin 7) → (i : Fin (sites h.val).length) →
    Search ((sites h.val)[i.val]).1 × PoolAns ((sites h.val)[i.val]).2

/-- The tensor-factor event at a site (Section 6.3): one of the challenge elements of an
extension opening reduction is the zero of `F_{q^4}`. The model takes each of the 94 factors of
the tensor factors to be one challenge element; the paper proof uses only that each vanishes
with probability `1/q^4`. -/
def tensorZero (h : Fin 7) (i : Fin (sites h.val).length)
    (a : PoolAns ((sites h.val)[i.val]).2) : Prop :=
  (sites h.val).length - eorSites h.val ≤ i.val ∧
    ∃ j < ((sites h.val)[i.val]).2, ∀ c, poolElt _ a j c = 0

/-- A site of the phase with a failing proof-of-work search. -/
def frontPow (f : Front) : Prop := ∃ h i, ¬ searchOK _ (f h i).1

/-- A site of the phase whose field pool runs out or whose tensor factor is zero. -/
def frontZF (f : Front) : Prop := ∃ h i, ¬ poolOK _ (f h i).2 ∨ tensorZero h i (f h i).2

/-- The sites of a block in order: a failed search aborts, a failed pool or a zero tensor
factor ends the phase. -/
def siteScan {ι : Type} (pow zf : ι → Prop) : List ι → Res Unit
  | [] => .ok ()
  | i :: l => if pow i then .powFail else if zf i then .fail else siteScan pow zf l

theorem siteScan_pow {ι : Type} (pow zf : ι → Prop) :
    ∀ l : List ι, siteScan pow zf l = .powFail → ∃ i, pow i
  | [], h => by simp [siteScan] at h
  | i :: l, h => by
    unfold siteScan at h
    by_cases hp : pow i
    · exact ⟨i, hp⟩
    · simp only [hp, ↓reduceIte] at h
      by_cases hz : zf i
      · simp [hz] at h
      · simp only [hz, ↓reduceIte] at h
        exact siteScan_pow pow zf l h

theorem siteScan_fail {ι : Type} (pow zf : ι → Prop) :
    ∀ l : List ι, siteScan pow zf l = .fail → ∃ i, zf i
  | [], h => by simp [siteScan] at h
  | i :: l, h => by
    unfold siteScan at h
    by_cases hp : pow i
    · simp [hp] at h
    · simp only [hp, ↓reduceIte] at h
      by_cases hz : zf i
      · exact ⟨i, hz⟩
      · simp only [hz, ↓reduceIte] at h
        exact siteScan_fail pow zf l h

/-- The once-only sites of block `h`. -/
def block (h : ℕ) (f : Front) : Res Unit :=
  if hh : h < 7 then
    siteScan (fun i => ¬ searchOK _ (f ⟨h, hh⟩ i).1)
      (fun i => ¬ poolOK _ (f ⟨h, hh⟩ i).2 ∨ tensorZero ⟨h, hh⟩ i (f ⟨h, hh⟩ i).2)
      (List.finRange (sites h).length)
  else .ok ()

/-- The oracle answers outside every root phase: the setup scalars and the 262,528 offsets of
site `E_0`, which are derived in `Y_0`. The number of setup scalars is a placeholder: no
statement reads it. -/
abbrev Pre : Type := (Fin (2 ^ 23) → Zq) × (Fin 262528 → Zq)

/-- The `Z_q` offsets of one key: `n` ring elements and `nB` scalars with binary digits. -/
abbrev Offs (n nB : ℕ) : Type := (Fin n → Fin 128 → Zq) × (Fin nB → Zq)

/-- `Φ_h`: the `Z_q` offsets drawn between fold `h − 1` and the attempts of fold `h`, first
those of key `T_h` (`u_t`, `u_F1`, `u_F2`), then those of key `E_h` (`u_e`, `u_H1`, `u_H2`).
Lengths from `soundness/cost.log`. -/
def Ph : ℕ → Type
  | 1 => Fin 283136 → Zq
  | 2 => Offs 300 384 × Offs 30 384
  | 3 => Offs 96 384 × Offs 12 384
  | 4 => Offs 56 0 × Offs 8 0
  | 5 => Offs 56 0 × Offs 7 0
  | _ => Unit

instance fPh : ∀ h, Fintype (Ph h)
  | 0 => inferInstanceAs (Fintype Unit)
  | 1 => inferInstanceAs (Fintype (Fin 283136 → Zq))
  | 2 => inferInstanceAs (Fintype (Offs 300 384 × Offs 30 384))
  | 3 => inferInstanceAs (Fintype (Offs 96 384 × Offs 12 384))
  | 4 => inferInstanceAs (Fintype (Offs 56 0 × Offs 8 0))
  | 5 => inferInstanceAs (Fintype (Offs 56 0 × Offs 7 0))
  | _ + 6 => inferInstanceAs (Fintype Unit)

instance nPh : ∀ h, Nonempty (Ph h)
  | 0 => inferInstanceAs (Nonempty Unit)
  | 1 => inferInstanceAs (Nonempty (Fin 283136 → Zq))
  | 2 => inferInstanceAs (Nonempty (Offs 300 384 × Offs 30 384))
  | 3 => inferInstanceAs (Nonempty (Offs 96 384 × Offs 12 384))
  | 4 => inferInstanceAs (Nonempty (Offs 56 0 × Offs 8 0))
  | 5 => inferInstanceAs (Nonempty (Offs 56 0 × Offs 7 0))
  | _ + 6 => inferInstanceAs (Nonempty Unit)

/-- The fold-work targets of L0 to T (K3). -/
def foldTarget (h : ℕ) : ℕ := [10, 6, 4, 3, 3, 3, 3].getD h 3

/-- The proof-of-work answers of one attempt of stage `h`. -/
abbrev Pw (h : ℕ) : Type := Search (foldTarget h)

/-- The other answers of one attempt (L11): the challenge message, as candidates of 128, 129
and 130 bits, and at L2 to L5 the response offset, one byte per coordinate reduced to the
window (E0: 256, 32, 64 and 64 values). -/
def At : ℕ → Type
  | 0 => Fin 1024 → Fin (2 ^ 128)
  | 1 => Fin 110 → Fin (2 ^ 129)
  | 2 => (Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)
  | 3 => (Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)
  | 4 => (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)
  | 5 => (Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)
  | _ => Fin 151 → Fin (2 ^ 130)

instance fAt : ∀ h, Fintype (At h)
  | 0 => inferInstanceAs (Fintype (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Fintype (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Fintype ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Fintype ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Fintype ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Fintype ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Fintype (Fin 151 → Fin (2 ^ 130)))

instance nAt : ∀ h, Nonempty (At h)
  | 0 => inferInstanceAs (Nonempty (Fin 1024 → Fin (2 ^ 128)))
  | 1 => inferInstanceAs (Nonempty (Fin 110 → Fin (2 ^ 129)))
  | 2 => inferInstanceAs (Nonempty ((Fin 30 → Fin (2 ^ 129)) × (Fin 1024 → Fin 128 → Fin 256)))
  | 3 => inferInstanceAs (Nonempty ((Fin 12 → Fin (2 ^ 129)) × (Fin 512 → Fin 128 → Fin 32)))
  | 4 => inferInstanceAs (Nonempty ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64)))
  | 5 => inferInstanceAs (Nonempty ((Fin 165 → Fin (2 ^ 130)) × (Fin 128 → Fin 128 → Fin 64)))
  | _ + 6 => inferInstanceAs (Nonempty (Fin 151 → Fin (2 ^ 130)))

/-! ### The request and the protocol maps the proof does not read -/

/-- An admitted request, with the maps of the protocol that the abort analysis quantifies over.
The abort bound is claimed for every value of this type.
* `s0`: the root witness; every value is legal (digits in `[−64, 63]`).
* `unrank0`, `filter`, `binLay3`, `binLay4`: layout parameters the notes do not fix.
* `build1`, `build2`: how `S_1` and `S_2` are assembled. The notes give their layout only through
  the folds (L15, L16), and ρ_0, ρ_1, ρ_2, π_3 and T_4in are claimed for every legal `S_1`
  and `S_2`.
* `imgT`, `imgE`: the values that the `Z_q` offsets of keys `T_h` and `E_h` are added to
  (commitment images and openings). They may read everything fixed before the key, and the
  `E_h` values may read the `T_h` cells. -/
structure Request where
  s0 : S0
  unrank0 : L0Unrank
  filter : Filter
  binLay3 : Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32
  binLay4 : Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32
  build1 : Pre → Front → S0 → At 0 → S1
  build2 : Pre → Front → S1 → Ph 1 → At 1 → S2
  imgT2 : Pre → Front → St 2 → Offs 300 384
  imgE2 : Pre → Front → St 2 → Offs 300 384 → Offs 30 384
  imgT3 : Pre → Front → St 3 → Offs 96 384
  imgE3 : Pre → Front → St 3 → Offs 96 384 → Offs 12 384
  imgT4 : Pre → Front → St 4 → Offs 56 0
  imgE4 : Pre → Front → St 4 → Offs 56 0 → Offs 8 0
  imgT5 : Pre → Front → St 5 → Offs 56 0
  imgE5 : Pre → Front → St 5 → Offs 56 0 → Offs 7 0

/-- The cells that offsets `φ` give: `image + offset`, key `T_h` first. -/
def shift {nT nE nB nB' : ℕ} (a : Offs nT nB) (b : Offs nT nB → Offs nE nB')
    (φ : Offs nT nB × Offs nE nB') : Offs nT nB × Offs nE nB' :=
  (φ.1 + a, φ.2 + b (φ.1 + a))

/-- For fixed images the cells are a bijective function of the offsets. This is the freshness
of the field cells (completeness-v2.md Lemma 5.2) in the model. -/
def shiftEquiv {nT nE nB nB' : ℕ} (a : Offs nT nB) (b : Offs nT nB → Offs nE nB') :
    Offs nT nB × Offs nE nB' ≃ Offs nT nB × Offs nE nB' :=
  (Equiv.addRight a).prodShear fun u => Equiv.addRight (b (u + a))

theorem shiftEquiv_apply {nT nE nB nB' : ℕ} (a : Offs nT nB) (b : Offs nT nB → Offs nE nB')
    (φ : Offs nT nB × Offs nE nB') : shiftEquiv a b φ = shift a b φ := rfl

/-- The next stage input from the tested value and the cells: the field elements are the
openings (key `E_h`) and then the images (key `T_h`); the binary scalars are those of `T_h` and
then those of `E_h`. The order of the openings and images is read from `l5scope/l5.md`
Section 2 for `S_5`. -/
def mkWit {nR nT nE nB : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT nB × Offs nE nB) :
    Wit nR (nE + nT) (nB + nB) where
  y := y
  fld f := if h : f.val < nE then c.2.1 ⟨f.val, h⟩ else c.1.1 ⟨f.val - nE, by omega⟩
  bin v := if h : v.val < nB then c.1.2 ⟨v.val, h⟩ else c.2.2 ⟨v.val - nB, by omega⟩

/-! ### The seven stages (Definition A, L1, L15, L16) -/

/-- L15: the L0 response, 2,560 ring elements of dimension 2,048. -/
def z0 (U : L0Unrank) (s : S0) (a : At 0) (p : Fin 2560) : Fin 2048 → ℤ :=
  fun k => ∑ r : Fin 1024,
    negMul (embed 64 32 2048 (mask0 U (a r).val)) (fun j => ((s r p j).val : ℤ) - 64) k

/-- (A3) at L0. -/
def ok0 (U : L0Unrank) (s : S0) (a : At 0) : Prop := InRange (-149796) 112347 (z0 U s a)

/-- L16: the L1 response, 256 ring elements of dimension 2,048. -/
def z1 (s : S1) (a : At 1) (p : Fin 256) : Fin 2048 → ℤ :=
  fun k => ∑ r : Fin 110,
    negMul (embed 128 16 2048 (mask31 (a r).val)) (fun j => ((s r p j).val : ℤ) - 4) k

/-- (A3) at L1. -/
def ok1 (s : S1) (a : At 1) : Prop := InRange (-2184) 1911 (z1 s a)

/-- The logical cells of `S_2`. -/
def cells2 (s : S2) (n : ℕ) (j : Fin 128) : ℤ :=
  if h : n < 30 * 1024 then
    ((s ⟨n / 1024, Nat.div_lt_of_lt_mul (Nat.mul_comm 30 1024 ▸ h)⟩
      ⟨n % 1024, Nat.mod_lt _ (by norm_num)⟩ j).val : ℤ) - 8
  else 0

/-- The tested value of L2: `y_2 = z_2 + o^(2)`, with `o^(2)` in `W_2 = [−136, 119]`. -/
def y2 (s : S2) (a : At 2) (p : Fin 1024) (k : Fin 128) : ℤ :=
  foldZ (fun r => mask31 (a.1 r).val) (cells2 s) p k + ((a.2 p k).val - 136)

/-- (A3) at L2. -/
def ok2 (s : S2) (a : At 2) : Prop := InRange (-2184) 1911 (y2 s a)

/-- An L2 attempt on cells `c`. -/
def try2 (s : S2) (c : Offs 300 384 × Offs 30 384) (a : At 2) : Option (St 3) :=
  if ok2 s a then some (mkWit (y2 s a) c) else none

/-- The tested value of L3: `y_3 = z_3 + o^(3)`, with `o^(3)` in `W_3 = [−16, 15]`. -/
def y3 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 3) (a : At 3) (p : Fin 512)
    (k : Fin 128) : ℤ :=
  foldZ (fun r => mask31 (a.1 r).val) (cells lay3 bl s) p k + ((a.2 p k).val - 16)

/-- (A3) at L3. -/
def ok3 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 3) (a : At 3) : Prop :=
  InRange (-528) 495 (y3 bl s a)

/-- An L3 attempt on cells `c`. -/
def try3 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 3)
    (c : Offs 96 384 × Offs 12 384) (a : At 3) : Option (St 4) :=
  if ok3 bl s a then some (mkWit (y3 bl s a) c) else none

/-- The L4 response for masks `m`. -/
def z4 (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (m : Fin 8 → Fin 128 → ℤ) : Fin 256 → Fin 128 → ℤ :=
  foldZ m (cells lay4 bl s)

/-- An L4 attempt on cells `c`: the pool (A2), the cap on `z_4` (A4), the range of
`y_4 = z_4 + o^(4)` (A3), with `o^(4)` in `W_4 = [−32, 31]`. -/
def try4 (F : Filter) (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (c : Offs 56 0 × Offs 8 0) (a : At 4) : Option (St 5) :=
  (poolMasks F 8 a.1).bind fun m =>
    if normSq (z4 bl s m) ≤ 776026197 ∧
        InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) then
      some (mkWit (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) c)
    else none

/-- The L5 response for masks `m`. -/
def z5 (s : St 5) (m : Fin 7 → Fin 128 → ℤ) : Fin 128 → Fin 128 → ℤ :=
  foldZ m (cells lay5 noBin s)

/-- An L5 attempt on cells `c`, as at L4, with the cap of C1. -/
def try5 (F : Filter) (s : St 5) (c : Offs 56 0 × Offs 7 0) (a : At 5) : Option (St 6) :=
  (poolMasks F 7 a.1).bind fun m =>
    if normSq (z5 s m) ≤ 1603011704 ∧
        InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32)) then
      some (mkWit (fun p k => z5 s m p k + ((a.2 p k).val - 32)) c)
    else none

/-- The Rice parameter-8 cost of a coordinate is `9 + ⌊u/256⌋` bits, `u` its zigzag code
(cited from `l5scope/l5.md`; the zigzag convention is the usual one, the source says only
`u ≤ 2|v|`). -/
def riceBits {P : ℕ} (z : Fin P → Fin 128 → ℤ) : ℕ :=
  ∑ p, ∑ k, (9 + (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256)

/-- A terminal attempt: the pool (A2), the 16-bit fit and the payload of at most 24,576 bytes
(T1), the cap (T2). -/
def tryT (F : Filter) (s : St 6) (a : At 6) : Option (St 7) :=
  (poolMasks F 5 a).bind fun m =>
    if InRange (-32768) 32767 (foldZ (P := 128) m (cells lay5 noBin s)) ∧
        riceBits (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 8 * 24576 ∧
        normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370 then
      some (foldZ m (cells lay5 noBin s))
    else none

/-- The tests of an attempt of stage `h` other than its proof of work, and the next stage
input. -/
def step : (h : ℕ) → Request → Pre → Front → St h → Ph h → At h → Option (St (h + 1))
  | 0, x, g, f, s, _, a => if ok0 x.unrank0 s a then some (x.build1 g f s a) else none
  | 1, x, g, f, s, φ, a => if ok1 s a then some (x.build2 g f s φ a) else none
  | 2, x, g, f, s, φ, a => try2 s (shift (x.imgT2 g f s) (x.imgE2 g f s) φ) a
  | 3, x, g, f, s, φ, a => try3 x.binLay3 s (shift (x.imgT3 g f s) (x.imgE3 g f s) φ) a
  | 4, x, g, f, s, φ, a => try4 x.filter x.binLay4 s (shift (x.imgT4 g f s) (x.imgE4 g f s) φ) a
  | 5, x, g, f, s, φ, a => try5 x.filter s (shift (x.imgT5 g f s) (x.imgE5 g f s) φ) a
  | 6, x, _, _, s, _, a => tryT x.filter s a
  | _ + 7, _, _, _, _, _, _ => none

/-- The fold chain of F′ at C1: L0 has one attempt per root phase (the nonce is the phase), L1
to T have 4,096; the candidate chain makes one attempt at L0 to L3. -/
def C1Spec : Spec where
  Req := Request
  Pre := Pre
  Front := Front
  St := St
  Ph := Ph
  Pw := Pw
  At := At
  Kx h := if h = 0 then 0 else 4095
  one h := h ≤ 3
  init x _ _ := x.s0
  block := block
  frontPow := frontPow
  frontZF := frontZF
  block_pow h f hb := by
    unfold block at hb
    by_cases hh : h < 7
    · simp only [hh, ↓reduceDIte] at hb
      obtain ⟨i, hi⟩ := siteScan_pow _ _ _ hb
      exact ⟨⟨h, hh⟩, i, hi⟩
    · simp [hh] at hb
  block_fail h f hb := by
    unfold block at hb
    by_cases hh : h < 7
    · simp only [hh, ↓reduceDIte] at hb
      obtain ⟨i, hi⟩ := siteScan_fail _ _ _ hb
      exact ⟨⟨h, hh⟩, i, hi⟩
    · simp [hh] at hb
  powOK h := searchOK (foldTarget h)
  step := step

/-- **The model**: P_256 with 256 root phases on the uniform law of
`Pre × (Fin 256 → Phase)`. -/
def C1Ideal : FoldChainModel where
  Request := Request
  Pre := Pre
  Phase := C1Spec.Phase
  Proof := St 7
  run x g ω := C1Spec.run x g 256 ω

end C1

/-! ## The rows of the table of Section 7, the covering and the assembly

Each row of the table of `completeness-final.md` Section 7 is a named predicate `Row…` on the
answers of one or two stages. `C1.cover_rows` is `completeness-v2.md` Lemma 4.4, and
`C1.abortBoundIdeal_of_rows` is the assembly: the twelve row bounds and the per-search
proof-of-work bound imply `AbortBoundIdeal C1Ideal`. -/

theorem uPr_comp_le {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Bal f)
    {A : β → Prop} {B : α → Prop} {c : ℝ} (h : ∀ a, B a → A (f a)) (hc : uPr β A ≤ c) :
    uPr α B ≤ c :=
  (uPr_mono h).trans ((hf.uPr A).le.trans hc)

theorem ite_some {α : Type} {p : Prop} [Decidable p] {a b : α}
    (h : (if p then some a else none) = some b) : p ∧ a = b := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hp, h⟩
  · simp [hp] at h

theorem ite_none {α : Type} {p : Prop} [Decidable p] {a : α}
    (h : (if p then some a else none) = none) : ¬ p := by
  intro hp
  simp [hp] at h

theorem bind_ite_some {α β : Type} {o : Option α} {C : α → Prop} [∀ m, Decidable (C m)]
    {W : α → β} {b : β} (h : (o.bind fun m => if C m then some (W m) else none) = some b) :
    ∃ m, o = some m ∧ C m ∧ W m = b := by
  cases o with
  | none => simp at h
  | some m =>
    have h' : (if C m then some (W m) else none) = some b := h
    exact ⟨m, rfl, ite_some h'⟩

theorem bind_ite_none {α β : Type} {o : Option α} {C : α → Prop} [∀ m, Decidable (C m)]
    {W : α → β} (h : (o.bind fun m => if C m then some (W m) else none) = none) (m : α)
    (hm : o = some m) : ¬ C m := by
  subst hm
  have h' : (if C m then some (W m) else none) = none := h
  exact ite_none h'

namespace C1

abbrev i0 : Fin 7 := ⟨0, by norm_num⟩
abbrev i1 : Fin 7 := ⟨1, by norm_num⟩
abbrev i2 : Fin 7 := ⟨2, by norm_num⟩
abbrev i3 : Fin 7 := ⟨3, by norm_num⟩
abbrev i4 : Fin 7 := ⟨4, by norm_num⟩
abbrev i5 : Fin 7 := ⟨5, by norm_num⟩
abbrev i6 : Fin 7 := ⟨6, by norm_num⟩

/-- The layouts of the binary cells: bijections between cell coefficients and scalar bits. -/
abbrev BinLay : Type := Fin 192 × Fin 128 ≃ Fin (384 + 384) × Fin 32

/-! ### Energies, legality and admission -/

/-- `E(S_4)`: the physical energy of the 8 × 256 cells of `S_4`. -/
def E4 (bl : BinLay) (s : St 4) : ℝ := energy 2048 (cells lay4 bl s)

/-- `E(S_5)`: the physical energy of the 7 × 128 cells of `S_5`. -/
def E5 (s : St 5) : ℝ := energy 896 (cells lay5 noBin s)

/-- `E(S_T)`: the physical energy of the 5 × 128 cells of `S_T`. -/
def ET (s : St 6) : ℝ := energy 640 (cells lay5 noBin s)

/-- `S_4` is legal: the L3 range test passed on its response part. -/
def Legal4 (s : St 4) : Prop := InRange (-528) 495 s.y

/-- `S_5` is legal: the L4 range test passed on its response part. -/
def Legal5 (s : St 5) : Prop := InRange (-2080) 2015 s.y

/-- `S_T` is legal: the L5 range test passed on its response part. -/
def Legal6 (s : St 6) : Prop := InRange (-2080) 2015 s.y

/-- Definition A at L4 without (A1): the pool gives 8 masks (A2), the cap holds (A4) and the
tested value is in range (A3). -/
def adm4 (F : Filter) (bl : BinLay) (s : St 4) (a : At 4) : Prop :=
  ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197 ∧
    InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))

/-- Definition A at L5 without (A1). -/
def adm5 (F : Filter) (s : St 5) (a : At 5) : Prop :=
  ∃ m, poolMasks F 7 a.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
    InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

/-- Definition A at T without (A1): pool, (T1) and (T2). -/
def admT (F : Filter) (s : St 6) (a : At 6) : Prop :=
  ∃ m, poolMasks F 5 a = some m ∧
    InRange (-32768) 32767 (foldZ (P := 128) m (cells lay5 noBin s)) ∧
    riceBits (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 8 * 24576 ∧
    normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370

/-- `π_5(S_5)`: the probability over one L5 attempt of `G_5` (the pool gives 7 masks, all in the
inner set `I`) and a range failure (completeness-v2.md Lemma 4.4). -/
def pi5 (F : Filter) (s : St 5) : ℝ :=
  uPr (At 5) fun a => ∃ m, poolMasks F 7 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
    ¬ InRange (-2080) 2015 (fun p k => z5 s m p k + ((a.2 p k).val - 32))

/-- `S_5 ∈ 𝒮_5 = {E(S_5) ≤ E*_5 and π_5(S_5) ≤ θ_5}`. -/
def In5 (F : Filter) (e5 θ5 : ℝ) (s : St 5) : Prop := E5 s ≤ e5 ∧ pi5 F s ≤ θ5

/-! ### The events of the rows on the answers they read

Field cells enter as uniform values: the model adds the offsets of `Φ_h` to images that are
fixed before them, and `shiftEquiv` turns that into a change of variables. -/

/-- X3 on the cells of `S_3`, the L2 attempt and the L3 attempt: L2 passes and the L3 range
test fails. -/
def X3loc (bl : BinLay) (s : S2) (w : (Ph 2 × At 2) × At 3) : Prop :=
  ok2 s w.1.2 ∧ ¬ ok3 bl (mkWit (y2 s w.1.2) w.1.1) w.2

/-- 𝔈_4 on the cells of `S_3` and `S_4` and the L2 and L3 attempts: both pass and
`E(S_4) > E*_4`. -/
def E4loc (bl3 bl4 : BinLay) (e4 : ℝ) (s : S2) (w : (Ph 2 × At 2) × (Ph 3 × At 3)) : Prop :=
  ok2 s w.1.2 ∧ ok3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2 ∧
    e4 < E4 bl4 (mkWit (y3 bl3 (mkWit (y2 s w.1.2) w.1.1) w.2.2) w.2.1)

/-- Row ρ_0: for every unranking map and every root witness, one L0 attempt is rejected with
probability at most `ρ`. -/
def Row0 (ρ : ℝ) : Prop :=
  ∀ (U : L0Unrank) (s : S0), uPr (At 0) (fun a => ¬ ok0 U s a) ≤ ρ

/-- Row ρ_1: for every legal `S_1`. -/
def Row1 (ρ : ℝ) : Prop := ∀ s : S1, uPr (At 1) (fun a => ¬ ok1 s a) ≤ ρ

/-- Row ρ_2: for every legal `S_2`. -/
def Row2 (ρ : ℝ) : Prop := ∀ s : S2, uPr (At 2) (fun a => ¬ ok2 s a) ≤ ρ

/-- Row π_3: for every binary layout and every legal `S_2`, over uniform field cells of `S_3`,
one L2 attempt and one L3 attempt. -/
def Row3 (π : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : S2), uPr ((Ph 2 × At 2) × At 3) (X3loc bl s) ≤ π

/-- Row T_4in: for every binary layout and every legal `S_2`, over uniform field cells of `S_3`
and `S_4`, one L2 attempt and one L3 attempt. -/
def Row4in (e4 τ : ℝ) : Prop :=
  ∀ (bl3 bl4 : BinLay) (s : S2),
    uPr ((Ph 2 × At 2) × (Ph 3 × At 3)) (E4loc bl3 bl4 e4 s) ≤ τ

/-- Row T_4ex: for every filter, layout and legal `S_4` with `E(S_4) ≤ E*_4`, all 4,096
attempts are rejected with probability at most `τ`. -/
def Row4ex (e4 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Fin 4096 → At 4) (fun a => ∀ k, ¬ adm4 F bl s (a k)) ≤ τ

/-- Row T_5in, energy: for every legal `S_4` with `E(S_4) ≤ E*_4`, over uniform field cells of
`S_5` and the 4,096 attempts, the first admitted attempt gives `E(S_5) > E*_5`. -/
def Row5inE (e4 e5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 F bl s w.1 (w.2 k)) = some s5 ∧ e5 < E5 s5)
      ≤ τ

/-- Row T_5in, range state: the same with `π_5(S_5) > θ_5`. -/
def Row5inS (e4 θ5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 F bl s w.1 (w.2 k)) = some s5 ∧
        θ5 < pi5 F s5) ≤ τ

/-- Row T_5ex: for every legal `S_5 ∈ 𝒮_5`. -/
def Row5ex (e5 θ5 τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 5), Legal5 s → In5 F e5 θ5 s →
    uPr (Fin 4096 → At 5) (fun a => ∀ k, ¬ adm5 F s (a k)) ≤ τ

/-- Row T_Tin: for every legal `S_5 ∈ 𝒮_5`, over uniform field cells of `S_T` and the 4,096
attempts, the first admitted attempt gives `E(S_T) > x_T`. -/
def RowTin (e5 θ5 xT τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 5), Legal5 s → In5 F e5 θ5 s →
    uPr (Ph 5 × (Fin 4096 → At 5))
      (fun w => ∃ s6, firstSome 4096 (fun k => try5 F s w.1 (w.2 k)) = some s6 ∧ xT < ET s6)
      ≤ τ

/-- Row T_Tex: for every legal `S_T` with `E(S_T) ≤ x_T`. -/
def RowTex (xT τ : ℝ) : Prop :=
  ∀ (F : Filter) (s : St 6), Legal6 s → ET s ≤ xT →
    uPr (Fin 4096 → At 6) (fun a => ∀ k, ¬ admT F s (a k)) ≤ τ

/-- Row δ: a field pool of the phase runs out or a tensor factor is zero. -/
def RowDelta (δ : ℝ) : Prop := uPr Front frontZF ≤ δ

/-- Section 6.4: one search at a target from 1 to 57 fails with probability at most `e`. -/
def RowPow (e : ℝ) : Prop :=
  ∀ g, 1 ≤ g → g ≤ 57 → uPr (Search g) (fun a => ¬ searchOK g a) ≤ e

end C1

end AkitaOffset

namespace Chain

open FinProb

section FirstAdmitted

/-- `f (ω_{k*}) · 1{k* exists}` for the first admitted index `k*` of the attempts `x`. -/
def sel {W : Type*} (adm : W → Prop) (f : W → ℝ) : (K : ℕ) → (Fin K → W) → ℝ
  | 0, _ => 0
  | K + 1, x => if adm (x 0) then f (x 0) else sel adm f K (Fin.tail x)

theorem sel_of_first {W : Type*} (adm : W → Prop) (f : W → ℝ) :
    ∀ (K : ℕ) (x : Fin K → W) (k : Fin K), adm (x k) → (∀ j, j < k → ¬ adm (x j)) →
      sel adm f K x = f (x k)
  | 0, _, k, _, _ => k.elim0
  | K + 1, x, k, hk, hlt => by
    refine Fin.cases ?_ (fun j => ?_) k (motive := fun k =>
      adm (x k) → (∀ j, j < k → ¬ adm (x j)) → sel adm f (K + 1) x = f (x k)) hk hlt
    · intro h0 _
      simp [sel, h0]
    · intro hj hltj
      have h0 : ¬ adm (x 0) := hltj 0 (Fin.succ_pos j)
      simp only [sel]
      simp only [h0, ↓reduceIte]
      exact sel_of_first adm f K (Fin.tail x) j hj fun i hi =>
        hltj i.succ (Fin.succ_lt_succ_iff.2 hi)

theorem sel_of_none {W : Type*} (adm : W → Prop) (f : W → ℝ) :
    ∀ (K : ℕ) (x : Fin K → W), (∀ j, ¬ adm (x j)) → sel adm f K x = 0
  | 0, _, _ => rfl
  | K + 1, x, h => by
    simp only [sel]
    simp only [h 0, ↓reduceIte]
    exact sel_of_none adm f K (Fin.tail x) fun j => h j.succ

theorem sel_add {W : Type*} (adm : W → Prop) (f g : W → ℝ) :
    ∀ (K : ℕ) (x : Fin K → W),
      sel adm (fun ω => f ω + g ω) K x = sel adm f K x + sel adm g K x
  | 0, _ => by simp [sel]
  | K + 1, x => by
    by_cases h0 : adm (x 0)
    · simp [sel, h0]
    · simp only [sel, h0, ↓reduceIte]
      exact sel_add adm f g K (Fin.tail x)

theorem sel_nonneg {W : Type*} (adm : W → Prop) (f : W → ℝ) (hf : ∀ ω, 0 ≤ f ω) :
    ∀ (K : ℕ) (x : Fin K → W), 0 ≤ sel adm f K x
  | 0, _ => le_rfl
  | K + 1, x => by
    by_cases h0 : adm (x 0)
    · simpa [sel, h0] using hf (x 0)
    · simp only [sel, h0, ↓reduceIte]
      exact sel_nonneg adm f hf K (Fin.tail x)

variable {W F : Type*} [Fintype W] [Fintype F]

/-- `K` i.i.d. attempts with law `Λ`. -/
def attempts (Λ : FinProb W) (K : ℕ) : FinProb (Fin K → W) := FinProb.pi fun _ => Λ

lemma E_attempts_succ (Λ : FinProb W) (K : ℕ) (X : (Fin (K + 1) → W) → ℝ) :
    (attempts Λ (K + 1)).E X
      = Λ.E fun w => (attempts Λ K).E fun y => X (Fin.cons w y) := by
  simp only [FinProb.E, attempts, FinProb.pi]
  rw [← (Fin.consEquiv fun _ : Fin (K + 1) => W).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_sum,
    mul_assoc]

/-- completeness-v2.md Lemma 5.3, identity, before the geometric sum is closed. -/
theorem E_sel (Λ : FinProb W) (adm : W → Prop) (f : W → ℝ) (K : ℕ) :
    (attempts Λ K).E (sel adm f K)
      = Λ.E (fun w => if adm w then f w else 0) * ∑ k ∈ range K, (1 - Λ.Pr adm) ^ k := by
  induction K with
  | zero => simp [FinProb.E, sel]
  | succ K ih =>
    rw [E_attempts_succ]
    have hinner : ∀ w, ((attempts Λ K).E fun y => sel adm f (K + 1) (Fin.cons w y))
        = (if adm w then f w else 0)
          + (attempts Λ K).E (sel adm f K) * (1 - if adm w then 1 else 0) := by
      intro w
      by_cases hw : adm w
      · simp [sel, hw, FinProb.E_const]
      · simp [sel, hw]
    simp only [hinner]
    rw [FinProb.E_add, FinProb.E_const_mul]
    rw [FinProb.E_one_sub_indicator, ih, geom_sum_succ]
    ring

/-- Exhaustion: all `K` attempts are rejected with probability `(1 - p)^K`. -/
theorem Pr_exhaust (Λ : FinProb W) (adm : W → Prop) (K : ℕ) :
    (attempts Λ K).Pr (fun x => ∀ k, ¬ adm (x k)) = (1 - Λ.Pr adm) ^ K := by
  unfold attempts
  rw [FinProb.Pr_pi_forall (fun _ : Fin K => Λ) fun _ w => ¬ adm w]
  simp [FinProb.Pr_not]

theorem one_sub_pow_le_exp {p : ℝ} (hp : p ≤ 1) (K : ℕ) : (1 - p) ^ K ≤ Real.exp (-(K * p)) := by
  have h : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  calc (1 - p) ^ K ≤ Real.exp (-p) ^ K := pow_le_pow_left₀ (by linarith) h K
    _ = Real.exp (-(K * p)) := by
        rw [← Real.exp_nat_mul]
        ring_nf

/-- completeness-final.md Lemma 5.3′, exhaustion clause. -/
theorem Pr_exhaust_le_exp (Λ : FinProb W) (adm : W → Prop) (K : ℕ) :
    (attempts Λ K).Pr (fun x => ∀ k, ¬ adm (x k)) ≤ Real.exp (-(K * Λ.Pr adm)) :=
  (Pr_exhaust Λ adm K).le.trans (one_sub_pow_le_exp (Λ.Pr_le_one adm) K)

/-- The space of completeness-final.md Section 5 with the `𝒜_h`-history fixed: `Φ` has law `ν`,
the attempts are i.i.d. `Λ` and independent of `Φ` (hypothesis (i)), and admission reads only the
attempt (hypothesis (ii)). -/
def stage (ν : FinProb F) (Λ : FinProb W) (K : ℕ) : FinProb (F × (Fin K → W)) :=
  ν.prod fun _ => attempts Λ K

/-- completeness-final.md Lemma 5.3′, the identity, with `f̄ ω = ν.E (f ω)`. -/
theorem first_admitted (ν : FinProb F) (Λ : FinProb W) (adm : W → Prop) (f : W → F → ℝ)
    (K : ℕ) (hp : 0 < Λ.Pr adm) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2)
      = (1 - (1 - Λ.Pr adm) ^ K) / Λ.Pr adm
        * Λ.E (fun ω => if adm ω then ν.E (f ω) else 0) := by
  unfold stage
  rw [FinProb.E_prod]
  simp only [E_sel]
  rw [FinProb.E_mul_const, FinProb.E_comm]
  have hgeom : ∑ k ∈ range K, (1 - Λ.Pr adm) ^ k = (1 - (1 - Λ.Pr adm) ^ K) / Λ.Pr adm := by
    rw [eq_div_iff hp.ne']
    have h := geom_sum_mul_neg (1 - Λ.Pr adm) K
    rwa [sub_sub_cancel] at h
  have hite : ∀ ω, (ν.E fun φ => if adm ω then f ω φ else 0)
      = if adm ω then ν.E (f ω) else 0 := by
    intro ω
    by_cases hω : adm ω
    · simp [hω]
    · simp [hω, FinProb.E_const]
  simp only [hite, hgeom]
  ring

/-- Ratio form of Lemma 5.3′, first inequality: for `adm ⊆ A'` and `f ≥ 0`,
`E[f(ω_{k*}, Φ) 1{k* exists}] ≤ (1/p) · E_Λ[1_{A'} f̄]`, which is `(Λ(A')/p) · E_Λ[f̄ | A']`. -/
theorem first_admitted_ratio (ν : FinProb F) (Λ : FinProb W) (adm A' : W → Prop)
    (f : W → F → ℝ) (K : ℕ) (hp : 0 < Λ.Pr adm) (hsub : ∀ ω, adm ω → A' ω)
    (hf : ∀ ω φ, 0 ≤ f ω φ) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2)
      ≤ Λ.E (fun ω => if A' ω then ν.E (f ω) else 0) / Λ.Pr adm := by
  rw [first_admitted ν Λ adm f K hp]
  have hbar : ∀ ω, 0 ≤ ν.E (f ω) := fun ω => ν.E_nonneg (hf ω)
  have h1 : Λ.E (fun ω => if adm ω then ν.E (f ω) else 0)
      ≤ Λ.E (fun ω => if A' ω then ν.E (f ω) else 0) := Λ.E_mono fun ω => by
    by_cases hω : adm ω
    · simp [hω, hsub ω hω]
    · simp only [hω, ↓reduceIte]
      split_ifs
      · exact hbar ω
      · exact le_rfl
  have h0 : 0 ≤ Λ.E (fun ω => if adm ω then ν.E (f ω) else 0) := Λ.E_nonneg fun ω => by
    split_ifs
    · exact hbar ω
    · exact le_rfl
  have hpow : 0 ≤ (1 - Λ.Pr adm) ^ K := pow_nonneg (by linarith [Λ.Pr_le_one adm]) K
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
  nlinarith

/-- Ratio form, second inequality: a bound `c` on `E_Λ[f̄ | A']` and `Λ(A') ≤ r · p` give
`E[f(ω_{k*}, Φ) 1{k* exists}] ≤ r · c`. -/
theorem first_admitted_ratio_bound (ν : FinProb F) (Λ : FinProb W) (adm A' : W → Prop)
    (f : W → F → ℝ) (K : ℕ) (hp : 0 < Λ.Pr adm) (hsub : ∀ ω, adm ω → A' ω)
    (hf : ∀ ω φ, 0 ≤ f ω φ) {r c : ℝ} (hc : 0 ≤ c)
    (hcond : Λ.E (fun ω => if A' ω then ν.E (f ω) else 0) ≤ Λ.Pr A' * c)
    (hr : Λ.Pr A' ≤ r * Λ.Pr adm) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2) ≤ r * c := by
  refine (first_admitted_ratio ν Λ adm A' f K hp hsub hf).trans ?_
  rw [div_le_iff₀ hp]
  nlinarith

/-- The supremum step of the ratio form. An attempt is `(m, o)` with `o` independent of the
masks `m`, and `A'` reads only `m`. A bound `c` on the `o`-average of `f̄` for every `m` bounds
the conditional expectation given `A'`. -/
theorem cond_le_of_forall_masks {Mk O : Type*} [Fintype Mk] [Fintype O]
    (ΛM : FinProb Mk) (ΛO : FinProb O) (A' : Mk → Prop) (fbar : Mk × O → ℝ) {c : ℝ}
    (h : ∀ m, A' m → (ΛO.E fun o => fbar (m, o)) ≤ c) :
    (ΛM.prod fun _ => ΛO).E (fun ω => if A' ω.1 then fbar ω else 0)
      ≤ (ΛM.prod fun _ => ΛO).Pr (fun ω => A' ω.1) * c := by
  rw [FinProb.E_prod, FinProb.Pr_prod, ← FinProb.E_mul_const]
  refine ΛM.E_mono fun m => ?_
  by_cases hm : A' m
  · simpa [hm, FinProb.Pr, FinProb.E_const] using h m hm
  · simp [hm, FinProb.Pr, FinProb.E_const]

/-- "The odd L5 term without the ratio": if `f̄ ≤ c` on every admitted attempt, then
`E[f(ω_{k*}, Φ) 1{k* exists}] ≤ (1 - (1 - p)^K) · c ≤ c`. -/
theorem first_admitted_no_ratio (ν : FinProb F) (Λ : FinProb W) (adm : W → Prop)
    (f : W → F → ℝ) (K : ℕ) (hp : 0 < Λ.Pr adm) {c : ℝ} (hc : 0 ≤ c)
    (hbar : ∀ ω, adm ω → ν.E (f ω) ≤ c) :
    (stage ν Λ K).E (fun p => sel adm (fun ω => f ω p.1) K p.2)
        ≤ (1 - (1 - Λ.Pr adm) ^ K) * c
      ∧ (1 - (1 - Λ.Pr adm) ^ K) * c ≤ c := by
  have hpow : 0 ≤ (1 - Λ.Pr adm) ^ K := pow_nonneg (by linarith [Λ.Pr_le_one adm]) K
  have hpow1 : (1 - Λ.Pr adm) ^ K ≤ 1 :=
    pow_le_one₀ (by linarith [Λ.Pr_le_one adm]) (by linarith)
  refine ⟨?_, by nlinarith⟩
  rw [first_admitted ν Λ adm f K hp]
  have h1 : Λ.E (fun ω => if adm ω then ν.E (f ω) else 0) ≤ Λ.Pr adm * c := by
    unfold FinProb.Pr
    rw [← FinProb.E_mul_const]
    refine Λ.E_mono fun ω => ?_
    by_cases hω : adm ω
    · simpa [hω] using hbar ω hω
    · simp [hω]
  rw [div_mul_eq_mul_div, div_le_iff₀ hp]
  have hk : 0 ≤ 1 - (1 - Λ.Pr adm) ^ K := by linarith
  nlinarith

end FirstAdmitted

end Chain

namespace OffsetDigit

/-- The `b` balanced offsets `[-h, h)`. -/
def offsets (b : ℕ) : Finset ℤ := Ico (-half b) (half b)

variable {b : ℕ}

theorem two_mul_half (hb : Even b) : 2 * half b = b := by
  obtain ⟨k, rfl⟩ := hb
  unfold half
  omega

theorem card_offsets (hb : Even b) : #(offsets b) = b := by
  have h2 := two_mul_half hb
  rw [offsets, Int.card_Ico]
  omega

theorem lowDigit_modEq (x : ℤ) : lowDigit b x ≡ x [ZMOD b] := by
  have h := (Int.mod_modEq (x + half b) b).sub_right (half b)
  simpa [lowDigit] using h

theorem lowDigit_congr {x y : ℤ} (h : x ≡ y [ZMOD b]) : lowDigit b x = lowDigit b y := by
  unfold lowDigit
  rw [show (x + half b) % b = (y + half b) % b from h.add_right _]

theorem lowDigit_mem (hb : Even b) (hb0 : 0 < b) (x : ℤ) : lowDigit b x ∈ offsets b := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have h1 := Int.emod_nonneg (x + half b) hb'.ne'
  have h3 := Int.emod_lt_of_pos (x + half b) hb'
  simp only [offsets, lowDigit, mem_Ico]
  constructor <;> linarith

theorem lowDigit_of_mem (hb : Even b) {d : ℤ} (hd : d ∈ offsets b) : lowDigit b d = d := by
  have h2 := two_mul_half hb
  simp only [offsets, mem_Ico] at hd
  unfold lowDigit
  rw [Int.emod_eq_of_lt (by linarith) (by linarith)]
  ring

/-- D1: the shifted low digit `u ↦ lowDigit b (x + u)` permutes the offsets. -/
theorem lowDigit_bijOn (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    Set.BijOn (fun u ↦ lowDigit b (x + u)) (offsets b) (offsets b) := by
  refine Set.InvOn.bijOn (f' := fun d ↦ lowDigit b (d - x)) ⟨?_, ?_⟩
    (fun _ _ ↦ lowDigit_mem hb hb0 _) (fun _ _ ↦ lowDigit_mem hb hb0 _)
  · intro u hu
    have h := (lowDigit_modEq (b := b) (x + u)).sub_right x
    rw [add_sub_cancel_left] at h
    simp only
    rw [lowDigit_congr h, lowDigit_of_mem hb hu]
  · intro d hd
    have h := (lowDigit_modEq (b := b) (d - x)).add_left x
    rw [add_sub_cancel] at h
    simp only
    rw [lowDigit_congr h, lowDigit_of_mem hb hd]

theorem sum_lowDigit {M : Type*} [AddCommMonoid M] (hb : Even b) (hb0 : 0 < b) (x : ℤ)
    (f : ℤ → M) : ∑ u ∈ offsets b, f (lowDigit b (x + u)) = ∑ d ∈ offsets b, f d :=
  let h := lowDigit_bijOn hb hb0 x
  sum_nbij _ (fun _ hu ↦ h.mapsTo hu) h.injOn h.surjOn (fun _ _ ↦ rfl)

theorem six_mul_sum_range_sq (n : ℕ) (c : ℤ) :
    6 * ∑ k ∈ range n, ((k : ℤ) - c) ^ 2
      = (n - 1) * n * (2 * n - 1) - 6 * c * n * (n - 1) + 6 * n * c ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; push_cast; ring

theorem twelve_mul_sum_sq (hb : Even b) : 12 * ∑ d ∈ offsets b, d ^ 2 = b * (b ^ 2 + 2) := by
  have h2 := two_mul_half hb
  have hn : (half b - -half b).toNat = b := by omega
  have hsum : ∑ d ∈ offsets b, d ^ 2 = ∑ k ∈ range b, ((k : ℤ) - half b) ^ 2 := by
    rw [offsets, Int.Ico_eq_finset_map, sum_map, hn]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
    ring
  have h6 := six_mul_sum_range_sq b (half b)
  rw [hsum]
  rw [← h2] at h6 ⊢
  linarith

/-- D1 corollary: the second moment of the shifted low digit does not depend on `x`. -/
theorem twelve_mul_sum_lowDigit_sq (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    12 * ∑ u ∈ offsets b, lowDigit b (x + u) ^ 2 = b * (b ^ 2 + 2) := by
  rw [sum_lowDigit hb hb0 x (· ^ 2), twelve_mul_sum_sq hb]

theorem top_eq (hb0 : 0 < b) (y : ℤ) : top b y = (y + half b) / b := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast hb0.ne'
  unfold top lowDigit
  rw [show y - ((y + half b) % b - half b) = b * ((y + half b) / b) by
    have := Int.emod_add_mul_ediv (y + half b) b
    linarith]
  exact Int.mul_ediv_cancel_left _ hb'

theorem lowDigit_add_mul_top (hb0 : 0 < b) (x : ℤ) : lowDigit b x + b * top b x = x := by
  have := Int.emod_add_mul_ediv (x + half b) b
  rw [top_eq hb0, lowDigit]
  linarith

theorem top_add_offset (hb : Even b) (hb0 : 0 < b) {x m r u : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) (hu : u ∈ offsets b) :
    top b (x + u) = m + if half b - r ≤ u then 1 else 0 := by
  have h2 := two_mul_half hb
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  simp only [offsets, mem_Ico] at hu
  rw [top_eq hb0, hx, show b * m + r + u + half b = r + u + half b + b * m by ring,
    Int.add_mul_ediv_left _ _ hb'.ne', add_comm m]
  congr 1
  split_ifs with h
  · exact ((Int.ediv_emod_unique (r := r + u + half b - b) (q := 1) hb').2
      ⟨by ring, by linarith, by linarith⟩).1
  · exact Int.ediv_eq_zero_of_lt (by linarith) (by linarith)

/-- D2: over the offsets the top digit takes only the values `m` and `m + 1`. -/
theorem top_add_offset_cases (hb : Even b) (hb0 : 0 < b) {x m r u : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) (hu : u ∈ offsets b) :
    top b (x + u) = m ∨ top b (x + u) = m + 1 := by
  rw [top_add_offset hb hb0 hx hr0 hrb hu]
  split_ifs <;> simp

theorem card_filter_le (hb : Even b) {r : ℤ} (hr0 : 0 ≤ r) (hrb : r < b) :
    (#{u ∈ offsets b | half b - r ≤ u} : ℤ) = r := by
  have h2 := two_mul_half hb
  rw [offsets, Ico_filter_le, max_eq_right (by linarith), Int.card_Ico]
  omega

/-- D2: the top digit equals `m + 1` for exactly `r` of the `b` offsets. -/
theorem card_top_succ (hb : Even b) (hb0 : 0 < b) {x m r : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) :
    (#{u ∈ offsets b | top b (x + u) = m + 1} : ℤ) = r := by
  rw [← card_filter_le hb hr0 hrb]
  congr 2
  refine filter_congr fun u hu ↦ ?_
  rw [top_add_offset hb hb0 hx hr0 hrb hu]
  split_ifs with h <;> simp [h]

/-- D2 closed form: `∑ top² = (b - r) m² + r (m + 1)²`. -/
theorem sum_top_sq (hb : Even b) (hb0 : 0 < b) {x m r : ℤ} (hx : x = b * m + r)
    (hr0 : 0 ≤ r) (hrb : r < b) :
    ∑ u ∈ offsets b, top b (x + u) ^ 2 = b * m ^ 2 + r * (2 * m + 1) := by
  calc ∑ u ∈ offsets b, top b (x + u) ^ 2
      = ∑ u ∈ offsets b, (m ^ 2 + (2 * m + 1) * if half b - r ≤ u then 1 else 0) :=
        sum_congr rfl fun u hu ↦ by
          rw [top_add_offset hb hb0 hx hr0 hrb hu]
          split_ifs <;> ring
    _ = b * m ^ 2 + r * (2 * m + 1) := by
        rw [sum_add_distrib, sum_const, ← mul_sum, sum_boole, card_filter_le hb hr0 hrb,
          card_offsets hb, nsmul_eq_mul]
        ring

/-- D2 bound: the mean of `top²` over the offsets is at most `x² / b² + 1 / 4`. -/
theorem sum_top_sq_le (hb : Even b) (hb0 : 0 < b) (x : ℤ) :
    4 * b ^ 2 * ∑ u ∈ offsets b, top b (x + u) ^ 2 ≤ b * (4 * x ^ 2 + b ^ 2) := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb0
  have key : ∀ m r : ℤ, 0 ≤ r → r < b →
      4 * b ^ 2 * ∑ u ∈ offsets b, top b (b * m + r + u) ^ 2
        ≤ b * (4 * (b * m + r) ^ 2 + b ^ 2) := by
    intro m r hr0 hrb
    rw [sum_top_sq hb hb0 rfl hr0 hrb]
    nlinarith [mul_nonneg hb'.le (sq_nonneg ((b : ℤ) - 2 * r))]
  have := key (x / b) (x % b) (Int.emod_nonneg _ hb'.ne') (Int.emod_lt_of_pos _ hb')
  rwa [Int.mul_ediv_add_emod] at this

end OffsetDigit

section BernsteinCopy

open MeasureTheory ProbabilityTheory

namespace Bernstein

/-! ### The scalar inequality -/

private lemma exp_mul_one_sub_le_one (y : ℝ) : Real.exp y * (1 - y) ≤ 1 := by
  have h := Real.add_one_le_exp (-y)
  have h1 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [mul_le_mul_of_nonneg_left h (Real.exp_pos y).le]

private lemma hasDerivAt_psi (y : ℝ) :
    HasDerivAt (fun y : ℝ => 2 + y - Real.exp y * (2 - y)) (1 - Real.exp y * (1 - y)) y := by
  have h := ((hasDerivAt_id' y).const_add 2).sub
    ((Real.hasDerivAt_exp y).mul ((hasDerivAt_const y (2 : ℝ)).sub (hasDerivAt_id' y)))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma psi_monotone : Monotone (fun y : ℝ => 2 + y - Real.exp y * (2 - y)) :=
  monotone_of_deriv_nonneg (fun y => (hasDerivAt_psi y).differentiableAt) fun y => by
    rw [(hasDerivAt_psi y).deriv]
    linarith [exp_mul_one_sub_le_one y]

private lemma hasDerivAt_phi (y : ℝ) :
    HasDerivAt (fun y : ℝ => 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y))
      ((2 + y - Real.exp y * (2 - y)) / 3) y := by
  have h := ((((hasDerivAt_id' y).const_mul (2 / 3 : ℝ)).const_add 1).add
      (((hasDerivAt_id' y).mul (hasDerivAt_id' y)).const_mul (1 / 6 : ℝ))).sub
    ((Real.hasDerivAt_exp y).mul
      ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_id' y).const_mul (1 / 3 : ℝ))))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

private lemma phi_nonneg (y : ℝ) :
    0 ≤ 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y) := by
  set φ : ℝ → ℝ := fun y => 1 + 2 / 3 * y + 1 / 6 * (y * y) - Real.exp y * (1 - 1 / 3 * y)
    with hφ
  have hφ0 : φ 0 = 0 := by simp [hφ]
  have hdiff : Differentiable ℝ φ := fun y => (hasDerivAt_phi y).differentiableAt
  have hderiv : ∀ y, deriv φ y = (2 + y - Real.exp y * (2 - y)) / 3 :=
    fun y => (hasDerivAt_phi y).deriv
  change 0 ≤ φ y
  rcases le_total 0 y with hy | hy
  · have hmono : MonotoneOn φ (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [interior_Ici] at hx
          rw [hderiv]
          have h : 2 + 0 - Real.exp 0 * (2 - 0) ≤ 2 + x - Real.exp x * (2 - x) :=
            psi_monotone (le_of_lt hx)
          rw [Real.exp_zero] at h
          exact div_nonneg (by linarith) (by norm_num)
    have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
    linarith
  · have hanti : AntitoneOn φ (Set.Iic 0) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun x hx => by
          rw [interior_Iic] at hx
          rw [hderiv]
          have h : 2 + x - Real.exp x * (2 - x) ≤ 2 + 0 - Real.exp 0 * (2 - 0) :=
            psi_monotone (le_of_lt hx)
          rw [Real.exp_zero] at h
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)
    have := hanti (Set.mem_Iic.2 hy) (Set.mem_Iic.2 le_rfl) hy
    linarith

/-- For `y ≤ b < 3`, `exp y ≤ 1 + y + y² / (2 (1 - b / 3))`. -/
theorem exp_le_one_add_add_sq {y b : ℝ} (hy : y ≤ b) (hb : b < 3) :
    Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - b / 3)) := by
  have hc : 0 < 1 - y / 3 := by linarith
  have hd : 0 < 1 - b / 3 := by linarith
  have hφ := phi_nonneg y
  have h1 : Real.exp y ≤ 1 + y + y ^ 2 / (2 * (1 - y / 3)) := by
    have e : 1 + y + y ^ 2 / (2 * (1 - y / 3))
        = ((1 + y) * (1 - y / 3) + y ^ 2 / 2) / (1 - y / 3) := by
      have h3 : (3 : ℝ) - y ≠ 0 := by linarith
      field_simp
    rw [e, le_div_iff₀ hc]
    nlinarith
  have h2 : y ^ 2 / (2 * (1 - y / 3)) ≤ y ^ 2 / (2 * (1 - b / 3)) :=
    div_le_div_of_nonneg_left (sq_nonneg y) (by linarith) (by linarith)
  linarith

/-! ### Bernstein's inequality over a probability measure -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The moment generating function of a centred variable bounded above by `M`, for
`0 ≤ l < 3 / M`. -/
theorem mgf_le_of_le [IsProbabilityMeasure μ] {Y : Ω → ℝ} {M l : ℝ} (hL2 : MemLp Y 2 μ)
    (hc : ∫ ω, Y ω ∂μ = 0) (hM : ∀ ω, Y ω ≤ M) (hl : 0 ≤ l) (hlM : l * M < 3) :
    mgf Y μ l ≤ Real.exp (l ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) := by
  have hint1 : Integrable Y μ := hL2.integrable one_le_two
  have hint2 : Integrable (fun ω => Y ω ^ 2) μ := hL2.integrable_sq
  set c : ℝ := l ^ 2 / (2 * (1 - l * M / 3)) with hcdef
  have hbound : ∀ ω, Real.exp (l * Y ω) ≤ 1 + l * Y ω + c * Y ω ^ 2 := fun ω => by
    have h := exp_le_one_add_add_sq (mul_le_mul_of_nonneg_left (hM ω) hl) hlM
    have e : c * Y ω ^ 2 = (l * Y ω) ^ 2 / (2 * (1 - l * M / 3)) := by
      rw [hcdef]
      ring
    rw [e]
    exact h
  have hexp : Integrable (fun ω => Real.exp (l * Y ω)) μ := by
    refine (integrable_const (Real.exp (l * M))).mono'
      (Real.measurable_exp.comp_aemeasurable
        (hL2.aestronglyMeasurable.aemeasurable.const_mul l)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hM ω) hl)
  have hR : ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ = 1 + c * ∫ ω, Y ω ^ 2 ∂μ := by
    have h1 : ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ
        = ∫ ω, (1 + l * Y ω) ∂μ + ∫ ω, c * Y ω ^ 2 ∂μ :=
      integral_add (f := fun ω => 1 + l * Y ω) (g := fun ω => c * Y ω ^ 2)
        ((integrable_const 1).add (hint1.const_mul l)) (hint2.const_mul c)
    have h2 : ∫ ω, (1 + l * Y ω) ∂μ = ∫ _ω, (1 : ℝ) ∂μ + ∫ ω, l * Y ω ∂μ :=
      integral_add (f := fun _ => (1 : ℝ)) (g := fun ω => l * Y ω) (integrable_const 1)
        (hint1.const_mul l)
    rw [h1, h2, integral_const_mul, integral_const_mul, hc]
    simp
  calc mgf Y μ l = ∫ ω, Real.exp (l * Y ω) ∂μ := rfl
    _ ≤ ∫ ω, (1 + l * Y ω + c * Y ω ^ 2) ∂μ :=
        integral_mono hexp
          (((integrable_const 1).add (hint1.const_mul l)).add (hint2.const_mul c)) hbound
    _ = 1 + c * ∫ ω, Y ω ^ 2 ∂μ := hR
    _ ≤ Real.exp (c * ∫ ω, Y ω ^ 2 ∂μ) := by
        have := Real.add_one_le_exp (c * ∫ ω, Y ω ^ 2 ∂μ)
        linarith
    _ = Real.exp (l ^ 2 * (∫ ω, Y ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) := by
        rw [hcdef]
        ring_nf

/-- **Bernstein's inequality**, centred form: independent variables with mean zero, each bounded
above by `M`, with second moments summing to at most `V`. -/
theorem measure_sum_ge_le_centered [IsProbabilityMeasure μ] {ι : Type*} {Y : ι → Ω → ℝ}
    (s : Finset ι) {V M t : ℝ} (hindep : iIndepFun Y μ) (hL2 : ∀ i, MemLp (Y i) 2 μ)
    (hc : ∀ i ∈ s, ∫ ω, Y i ω ∂μ = 0) (hM : ∀ i ∈ s, ∀ ω, Y i ω ≤ M)
    (hV : ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, Y i ω} ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hW0 : 0 < V + M * t / 3 := by positivity
  set W : ℝ := V + M * t / 3 with hW
  set l : ℝ := t / W with hldef
  have hl : 0 ≤ l := div_nonneg ht hW0.le
  have hlM : l * M < 3 := by
    rw [hldef, div_mul_eq_mul_div, div_lt_iff₀ hW0, hW]
    nlinarith
  have hd : 1 - l * M / 3 = V / W := by
    rw [hldef, hW]
    field_simp
    ring
  have hmeas : ∀ i, AEMeasurable (Y i) μ := fun i => (hL2 i).aestronglyMeasurable.aemeasurable
  have hmgf : mgf (∑ i ∈ s, Y i) μ l ≤ Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) := by
    rw [hindep.mgf_sum₀ hmeas s]
    calc ∏ i ∈ s, mgf (Y i) μ l
        ≤ ∏ i ∈ s, Real.exp (l ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) fun i hi =>
            mgf_le_of_le (hL2 i) (hc i hi) (hM i hi) hl hlM
      _ = Real.exp (∑ i ∈ s, l ^ 2 * (∫ ω, Y i ω ^ 2 ∂μ) / (2 * (1 - l * M / 3))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) := by
          refine Real.exp_le_exp.2 ?_
          rw [← Finset.sum_div, ← Finset.mul_sum]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV (sq_nonneg l)) ?_
          rw [hd]
          positivity
  have hint : Integrable (fun ω => Real.exp (l * (∑ i ∈ s, Y i) ω)) μ := by
    refine (integrable_const (Real.exp (l * (s.card * M)))).mono'
      (Real.measurable_exp.comp_aemeasurable
        ((Finset.aemeasurable_sum s fun i _ => hmeas i).const_mul l)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl)
    rw [Finset.sum_apply]
    calc ∑ i ∈ s, Y i ω ≤ ∑ _i ∈ s, M := Finset.sum_le_sum fun i hi => hM i hi ω
      _ = s.card * M := by simp
  have hch := measure_ge_le_exp_mul_mgf (μ := μ) (X := ∑ i ∈ s, Y i) t hl hint
  have hset : {ω | t ≤ ∑ i ∈ s, Y i ω} = {ω | t ≤ (∑ i ∈ s, Y i) ω} := by
    ext ω
    simp [Finset.sum_apply]
  rw [hset]
  refine hch.trans ?_
  calc Real.exp (-l * t) * mgf (∑ i ∈ s, Y i) μ l
      ≤ Real.exp (-l * t) * Real.exp (l ^ 2 * V / (2 * (1 - l * M / 3))) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-(t ^ 2) / (2 * W)) := by
        rw [← Real.exp_add, hd, hldef]
        congr 1
        field_simp
        ring

/-- **Bernstein's inequality** (Boucheron, Lugosi and Massart 2013, Corollary 2.11): independent
variables with `X i - E (X i) ≤ M`, means summing to at most `m` and variances summing to at most
`V`. -/
theorem measure_sum_ge_le [IsProbabilityMeasure μ] {ι : Type*} {X : ι → Ω → ℝ}
    (s : Finset ι) {m V M t : ℝ} (hindep : iIndepFun X μ) (hL2 : ∀ i, MemLp (X i) 2 μ)
    (hmean : ∑ i ∈ s, ∫ ω, X i ω ∂μ ≤ m) (hM : ∀ i ∈ s, ∀ ω, X i ω - ∫ ω, X i ω ∂μ ≤ M)
    (hV : ∑ i ∈ s, variance (X i) μ ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    μ.real {ω | m + t ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hYindep : iIndepFun (fun i ω => X i ω - ∫ ω, X i ω ∂μ) μ :=
    hindep.comp (fun i x => x - ∫ ω, X i ω ∂μ) fun i => measurable_id.sub_const _
  have hYL2 : ∀ i, MemLp (fun ω => X i ω - ∫ ω, X i ω ∂μ) 2 μ :=
    fun i => (hL2 i).sub (memLp_const _)
  have hYc : ∀ i ∈ s, ∫ ω, (X i ω - ∫ ω, X i ω ∂μ) ∂μ = 0 := fun i _ => by
    rw [integral_sub ((hL2 i).integrable one_le_two) (integrable_const _)]
    simp
  have hYV : ∑ i ∈ s, ∫ ω, (X i ω - ∫ ω, X i ω ∂μ) ^ 2 ∂μ ≤ V := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hV
    exact (variance_eq_integral (hL2 i).aestronglyMeasurable.aemeasurable).symm
  refine le_trans (measureReal_mono fun ω hω => ?_)
    (measure_sum_ge_le_centered s hYindep hYL2 hYc hM hYV hV0 hM0 ht)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [Finset.sum_sub_distrib]
  linarith

end Bernstein

namespace Chain


/-! ### The bridge between `FinProb` and measures -/

namespace FinProb

section Bridge

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]

/-- The measure with mass `P.w ω` at `ω`. -/
def toMeasure (P : FinProb Ω) : Measure Ω := ∑ ω, ENNReal.ofReal (P.w ω) • Measure.dirac ω

instance (P : FinProb Ω) : IsProbabilityMeasure P.toMeasure :=
  ⟨by
    simp only [toMeasure, sum_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => P.nonneg ω, P.sum_one, ENNReal.ofReal_one]⟩

variable [MeasurableSingletonClass Ω] (P : FinProb Ω)

theorem toMeasure_singleton (ω : Ω) : P.toMeasure {ω} = ENNReal.ofReal (P.w ω) := by
  simp only [toMeasure, sum_apply, smul_apply, MeasurableSet.singleton, Measure.dirac_apply',
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

theorem toMeasure_real_singleton (ω : Ω) : P.toMeasure.real {ω} = P.w ω := by
  rw [measureReal_def, toMeasure_singleton, ENNReal.toReal_ofReal (P.nonneg ω)]

/-- Expectations under `P` are integrals against `P.toMeasure`. -/
theorem integral_toMeasure (X : Ω → ℝ) : ∫ ω, X ω ∂P.toMeasure = P.E X := by
  rw [integral_fintype Integrable.of_finite]
  simp only [toMeasure_real_singleton, smul_eq_mul, E]

/-- Probabilities under `P` are measures under `P.toMeasure`. -/
theorem toMeasure_real (A : Ω → Prop) : P.toMeasure.real {ω | A ω} = P.Pr A := by
  rw [← integral_indicator_one MeasurableSet.of_discrete, integral_toMeasure]
  unfold Pr
  congr 1

/-- The weights of a probability measure on a finite type. -/
def ofMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] : FinProb Ω where
  w ω := μ.real {ω}
  nonneg _ := measureReal_nonneg
  sum_one := by simp

theorem toMeasure_ofMeasure (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (ofMeasure μ).toMeasure = μ :=
  Measure.ext_of_singleton fun ω => by
    rw [toMeasure_singleton]
    exact ENNReal.ofReal_toReal (measure_ne_top μ {ω})

theorem ofMeasure_toMeasure : ofMeasure P.toMeasure = P := by
  obtain ⟨w, h1, h2⟩ := P
  simp only [ofMeasure, FinProb.mk.injEq]
  funext ω
  exact toMeasure_real_singleton ⟨w, h1, h2⟩ ω

/-- Integrals against a probability measure on a finite type are `FinProb` expectations. -/
theorem ofMeasure_E (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) :
    (ofMeasure μ).E X = ∫ ω, X ω ∂μ := by
  rw [← integral_toMeasure, toMeasure_ofMeasure]

/-- Measures of events under a probability measure on a finite type are `FinProb`
probabilities. -/
theorem ofMeasure_Pr (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → Prop) :
    (ofMeasure μ).Pr A = μ.real {ω | A ω} := by
  rw [← toMeasure_real, toMeasure_ofMeasure]

end Bridge

section Uniform

variable (Ω : Type*) [Fintype Ω] [Nonempty Ω]

/-- The uniform law. -/
def uniform : FinProb Ω where
  w _ := 1 / Fintype.card Ω
  nonneg _ := by positivity
  sum_one := by simp

/-- `Target.lean`'s counting probability is the probability under `uniform`. -/
theorem uniform_Pr (A : Ω → Prop) : (uniform Ω).Pr A = AkitaOffset.uniformPr Ω A := by
  simp only [Pr, E, uniform, AkitaOffset.uniformPr, mul_ite, mul_one, mul_zero,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- The uniform law as a measure is Mathlib's `uniformOn Set.univ`. -/
theorem toMeasure_uniform [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    (uniform Ω).toMeasure = uniformOn Set.univ :=
  Measure.ext_of_singleton fun ω => by
    rw [toMeasure_singleton, uniformOn_univ, Measure.count_singleton]
    simp only [uniform]
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

end Uniform

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- Independent coordinates of different types with laws `Q i`. With a constant family of types
this is `pi` (`pi_eq_piD`). -/
def piD (Q : ∀ i, FinProb (D i)) : FinProb (∀ i, D i) where
  w x := ∏ i, (Q i).w (x i)
  nonneg x := prod_nonneg fun i _ => (Q i).nonneg (x i)
  sum_one := by
    have h := Finset.prod_univ_sum (fun i => (univ : Finset (D i))) fun i d => (Q i).w d
    simp only [Fintype.piFinset_univ, sum_one, prod_const_one] at h
    exact h.symm

theorem pi_eq_piD {D : Type*} [Fintype D] (Q : ι → FinProb D) : pi Q = piD Q := rfl

/-- The uniform law on a product is the product of the uniform laws. -/
theorem piD_uniform [∀ i, Nonempty (D i)] :
    piD (fun i => uniform (D i)) = uniform (∀ i, D i) := by
  simp only [piD, uniform, FinProb.mk.injEq]
  funext x
  rw [Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]

/-- The uniform law on a pair is the product of the uniform laws. -/
theorem prod_uniform {α β : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    (uniform α).prod (fun _ => uniform β) = uniform (α × β) := by
  simp only [prod, uniform, FinProb.mk.injEq]
  funext x
  rw [Fintype.card_prod, Nat.cast_mul]
  field_simp

variable [∀ i, MeasurableSpace (D i)] [∀ i, MeasurableSingletonClass (D i)]

/-- `piD` is Mathlib's product measure. -/
theorem toMeasure_piD (Q : ∀ i, FinProb (D i)) :
    (piD Q).toMeasure = Measure.pi fun i => (Q i).toMeasure :=
  Measure.ext_of_singleton fun x => by
    rw [toMeasure_singleton, Measure.pi_singleton]
    simp only [toMeasure_singleton, piD]
    exact ENNReal.ofReal_prod_of_nonneg fun i _ => (Q i).nonneg _

/-- Functions of distinct coordinates are independent under `piD`. -/
theorem iIndepFun_piD (Q : ∀ i, FinProb (D i)) (X : ∀ i, D i → ℝ) :
    iIndepFun (fun i (x : ∀ i, D i) => X i (x i)) (piD Q).toMeasure := by
  rw [toMeasure_piD]
  exact iIndepFun_pi fun i => Measurable.of_discrete.aemeasurable

/-- The law of one coordinate under `piD`. -/
theorem integral_piD_eval (Q : ∀ i, FinProb (D i)) (i : ι) (f : D i → ℝ) :
    ∫ x, f (x i) ∂(piD Q).toMeasure = (Q i).E f := by
  rw [toMeasure_piD, integral_comp_eval (μ := fun i => (Q i).toMeasure)
    (Measurable.of_discrete.aestronglyMeasurable), integral_toMeasure]

end Pi

end FinProb

end Chain

/-! ### Certified exponentials -/

namespace Bernstein

/-- `exp (-x) ≤ c` from `k + f ≤ x`, the lower bound `2.7182818283 < e` and a Taylor partial sum
of `exp f`. -/
theorem exp_neg_le (k n : ℕ) {f x c : ℝ} (hf : 0 ≤ f) (hx : k + f ≤ x) (hc : 0 ≤ c)
    (h : 1 ≤ c * ((2.7182818283 : ℝ) ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ))) :
    Real.exp (-x) ≤ c := by
  have h1 : (2.7182818283 : ℝ) ^ k ≤ Real.exp k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k
  have h2 := Real.sum_le_exp_of_nonneg hf n
  have h3 : Real.exp k * Real.exp f ≤ Real.exp x := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 hx
  have h4 : (2.7182818283 : ℝ) ^ k * ∑ i ∈ range n, f ^ i / (i.factorial : ℝ)
      ≤ Real.exp k * Real.exp f :=
    mul_le_mul h1 h2 (sum_nonneg fun i _ => by positivity) (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  exact h.trans (mul_le_mul_of_nonneg_left (h4.trans h3) hc)

/-- `tail_LF(δ_F)` of completeness-v2.md Lemma 5.4 Step 2 at `V_LF ≤ 2,838,639,496`,
`M_LF ≤ 2,051`, `δ_F = 192,871`. -/
theorem tail_LF_le :
    Real.exp (-((192871 : ℝ) ^ 2) / (2 * (2838639496 + 2051 * 192871 / 3))) ≤ 0.001908489 := by
  rw [neg_div]
  refine exp_neg_le 6 14 (f := 0.2614434512) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_5(E*_5 - μ_5)` of completeness-v2.md Section 7.4 at `V_5 ≤ 22,595,696,813`,
`M_5 ≤ 6,830`, `δ_5 = 572,607`. -/
theorem tail_5_le :
    Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3))) ≤ 0.001049355 := by
  rw [neg_div]
  refine exp_neg_le 6 14 (f := 0.85958) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

/-- `tail_T(x_T - m*)` of completeness-v2.md Section 7.6 at `V_T ≤ 17,413,516,453`,
`M_T ≤ 6,830`, `x_T - m* ≥ 1,400,000`. -/
theorem tail_T_le :
    Real.exp (-((1400000 : ℝ) ^ 2) / (2 * (17413516453 + 6830 * 1400000 / 3)))
      ≤ 2.189 / 10 ^ 21 := by
  rw [neg_div]
  refine exp_neg_le 47 14 (f := 0.57085) (by norm_num) (by norm_num) (by norm_num) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

end Bernstein

/-! ### Bernstein's inequality over `FinProb` products -/

namespace Chain

namespace FinProb

/-- Variance. -/
def Var {Ω : Type*} [Fintype Ω] (P : FinProb Ω) (X : Ω → ℝ) : ℝ :=
  P.E fun ω => (X ω - P.E X) ^ 2

section BernsteinPi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → Type*} [∀ i, Fintype (D i)]

/-- **Bernstein's inequality on a finite product space.** Unit `i` is a function `X i` of
coordinate `i` alone, with `X i - E (X i) ≤ M`; the means sum to at most `m` and the variances to
at most `V`. -/
theorem bernstein_piD (Q : ∀ i, FinProb (D i)) (X : ∀ i, D i → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q i).E (X i) ≤ m) (hM : ∀ i d, X i d - (Q i).E (X i) ≤ M)
    (hV : ∑ i, (Q i).Var (X i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (piD Q).Pr (fun x => m + t ≤ ∑ i, X i (x i))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  let _ : ∀ i, MeasurableSpace (D i) := fun _ => ⊤
  have : ∀ i, MeasurableSingletonClass (D i) :=
    fun _ => ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hint : ∀ i, ∫ x, X i (x i) ∂(piD Q).toMeasure = (Q i).E (X i) :=
    fun i => integral_piD_eval Q i (X i)
  rw [← toMeasure_real]
  refine Bernstein.measure_sum_ge_le (μ := (piD Q).toMeasure)
    (X := fun i (x : ∀ i, D i) => X i (x i)) univ (iIndepFun_piD Q X)
    (fun i => MemLp.of_discrete) ?_ ?_ ?_ hV0 hM0 ht
  · simpa only [hint] using hmean
  · intro i _ x
    rw [hint]
    exact hM i (x i)
  · refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hV
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hint]
    exact integral_piD_eval Q i fun d => (X i d - (Q i).E (X i)) ^ 2

/-- `bernstein_piD` for `Chain.lean`'s `pi`. -/
theorem bernstein_pi {D : Type*} [Fintype D] (Q : ι → FinProb D) (X : ι → D → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q i).E (X i) ≤ m) (hM : ∀ i d, X i d - (Q i).E (X i) ≤ M)
    (hV : ∑ i, (Q i).Var (X i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (pi Q).Pr (fun x => m + t ≤ ∑ i, X i (x i))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) :=
  bernstein_piD Q X hmean hM hV hV0 hM0 ht

/-- **Conditional form.** The history `h` has law `μ`; given `h` the units are independent with
laws `Q h i`, and the unit functions may depend on `h`. If the hypotheses hold on every history
of `G` with the same `m`, `V`, `M`, the tail bound holds jointly with `G`. -/
theorem bernstein_cond {H : Type*} [Fintype H] (μ : FinProb H) (Q : H → ∀ i, FinProb (D i))
    (X : H → ∀ i, D i → ℝ) (G : H → Prop) {m V M t : ℝ}
    (hmean : ∀ h, G h → ∑ i, (Q h i).E (X h i) ≤ m)
    (hM : ∀ h, G h → ∀ i d, X h i d - (Q h i).E (X h i) ≤ M)
    (hV : ∀ h, G h → ∑ i, (Q h i).Var (X h i) ≤ V) (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (μ.prod fun h => piD (Q h)).Pr (fun p => G p.1 ∧ m + t ≤ ∑ i, X p.1 i (p.2 i))
      ≤ μ.Pr G * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  rw [Pr_prod, show μ.Pr G * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3)))
    = μ.E (fun h => (if G h then 1 else 0) * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))))
    from (μ.E_mul_const _ _).symm]
  refine μ.E_mono fun h => ?_
  by_cases hG : G h
  · simp only [hG, true_and, ↓reduceIte, one_mul]
    exact bernstein_piD (Q h) (X h) (hmean h hG) (hM h hG) (hV h hG) hV0 hM0 ht
  · simp [hG, Pr, E_const]

end BernsteinPi

section TwoBlocks

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- A product over `ι₁ ⊕ ι₂` is the product of the two blocks. -/
theorem E_piD_sum {D : ι₁ ⊕ ι₂ → Type*} [∀ k, Fintype (D k)] (Q : ∀ k, FinProb (D k))
    (g : (∀ i, D (Sum.inl i)) → (∀ j, D (Sum.inr j)) → ℝ) :
    (piD Q).E (fun x => g (fun i => x (Sum.inl i)) (fun j => x (Sum.inr j)))
      = (piD fun i => Q (Sum.inl i)).E fun o => (piD fun j => Q (Sum.inr j)).E fun φ => g o φ := by
  simp only [E, piD]
  rw [← (Equiv.sumPiEquivProdPi D).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun o _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun φ _ => ?_
  rw [Fintype.prod_sum_type]
  simp only [Equiv.sumPiEquivProdPi, Equiv.coe_fn_symm_mk]
  ring

universe u

variable {D₁ : ι₁ → Type u} {D₂ : ι₂ → Type u} [∀ i, Fintype (D₁ i)] [∀ j, Fintype (D₂ j)]

/-- **Bernstein's inequality for two independent blocks of units** with different coordinate
types, in the nested form `E_o Pr_φ` that `Chain.cond_le_of_forall_masks` consumes. -/
theorem bernstein_two_blocks (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m V M t : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ M) (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ M)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ V)
    (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  let inst : ∀ k, Fintype (Sum.elim D₁ D₂ k) :=
    fun k => Sum.rec (motive := fun k => Fintype (Sum.elim D₁ D₂ k))
      (fun i => (inferInstance : Fintype (D₁ i))) (fun j => (inferInstance : Fintype (D₂ j))) k
  let Q : ∀ k, FinProb (Sum.elim D₁ D₂ k) :=
    fun k => Sum.rec (motive := fun k => FinProb (Sum.elim D₁ D₂ k)) Q₁ Q₂ k
  let X : ∀ k, Sum.elim D₁ D₂ k → ℝ :=
    fun k => Sum.rec (motive := fun k => Sum.elim D₁ D₂ k → ℝ) X₁ X₂ k
  have h := bernstein_piD Q X (m := m) (V := V) (M := M) (t := t)
    (by rw [Fintype.sum_sum_type]; exact hmean)
    (by rintro (i | j) d; exacts [hM₁ i d, hM₂ j d])
    (by rw [Fintype.sum_sum_type]; exact hV) hV0 hM0 ht
  calc (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      = (piD Q).E (fun x => if m + t ≤ ∑ i, X₁ i (x (Sum.inl i)) + ∑ j, X₂ j (x (Sum.inr j))
          then 1 else 0) :=
        (E_piD_sum Q fun o φ => if m + t ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j) then 1 else 0).symm
    _ = (piD Q).Pr (fun x => m + t ≤ ∑ k, X k (x k)) :=
        congrArg (piD Q).E (funext fun x =>
          congrArg (fun s : ℝ => if m + t ≤ s then (1 : ℝ) else 0)
            (Fintype.sum_sum_type fun k => X k (x k)).symm)
    _ ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := h

/-- The hypothesis `hcond` of `Chain.first_admitted_ratio_bound` and `Chain.entry_row` for an
energy tail, with `Λ = ΛM.prod fun _ => piD Q₁` (masks, then the response offset), `ν = piD Q₂`
(the fresh field cells), `A'` reading the masks only and
`f ω φ = 1{m + t ≤ energy}`. The unit functions may depend on the masks. -/
theorem entry_hcond_of_bernstein {Mk : Type*} [Fintype Mk] (ΛM : FinProb Mk) (A' : Mk → Prop)
    (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : Mk → ∀ i, D₁ i → ℝ) (X₂ : Mk → ∀ j, D₂ j → ℝ) {m V M t : ℝ}
    (hmean : ∀ k, A' k → ∑ i, (Q₁ i).E (X₁ k i) + ∑ j, (Q₂ j).E (X₂ k j) ≤ m)
    (hM₁ : ∀ k, A' k → ∀ i d, X₁ k i d - (Q₁ i).E (X₁ k i) ≤ M)
    (hM₂ : ∀ k, A' k → ∀ j d, X₂ k j d - (Q₂ j).E (X₂ k j) ≤ M)
    (hV : ∀ k, A' k → ∑ i, (Q₁ i).Var (X₁ k i) + ∑ j, (Q₂ j).Var (X₂ k j) ≤ V)
    (hV0 : 0 < V) (hM0 : 0 ≤ M) (ht : 0 ≤ t) :
    (ΛM.prod fun _ => piD Q₁).E (fun ω => if A' ω.1 then
        (piD Q₂).E (fun φ =>
          if m + t ≤ ∑ i, X₁ ω.1 i (ω.2 i) + ∑ j, X₂ ω.1 j (φ j) then 1 else 0) else 0)
      ≤ (ΛM.prod fun _ => piD Q₁).Pr (fun ω => A' ω.1)
        * Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) :=
  cond_le_of_forall_masks ΛM (piD Q₁) A'
    (fun ω => (piD Q₂).E fun φ =>
      if m + t ≤ ∑ i, X₁ ω.1 i (ω.2 i) + ∑ j, X₂ ω.1 j (φ j) then 1 else 0)
    fun k hk => bernstein_two_blocks Q₁ Q₂ (X₁ k) (X₂ k) (hmean k hk) (hM₁ k hk) (hM₂ k hk)
      (hV k hk) hV0 hM0 ht

/-! ### The three tails -/

/-- completeness-v2.md Lemma 5.4 Step 2: `Pr[U + Φ_4 ≥ m + δ_F] ≤ 0.001908489`, where `m` bounds
the mean (`μ_U + μ_F`), block 1 is the low digits and block 2 the field cells. -/
theorem tail_LF_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 2051)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 2051)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 2838639496) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + 192871 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 0.001908489 :=
  (bernstein_two_blocks Q₁ Q₂ X₁ X₂ hmean hM₁ hM₂ hV (by norm_num) (by norm_num)
    (by norm_num)).trans Bernstein.tail_LF_le

/-- completeness-v2.md Section 7.4, energy: `Pr[E(S_5) ≥ m + δ_5] ≤ 0.001049355`, where `m`
bounds the mean (`μ_5`), block 1 is the response units and block 2 the field units. -/
theorem tail_5_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ) {m : ℝ}
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ m)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 6830)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 6830)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 22595696813) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => m + 572607 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 0.001049355 :=
  (bernstein_two_blocks Q₁ Q₂ X₁ X₂ hmean hM₁ hM₂ hV (by norm_num) (by norm_num)
    (by norm_num)).trans Bernstein.tail_5_le

/-- completeness-v2.md Section 7.6: `Pr[E(S_T) ≥ x_T] ≤ 2.189e-21` at `x_T = 36,098,785`, with
the mean at most `34,698,785` (`m*` rounded up). -/
theorem tail_T_row (Q₁ : ∀ i, FinProb (D₁ i)) (Q₂ : ∀ j, FinProb (D₂ j))
    (X₁ : ∀ i, D₁ i → ℝ) (X₂ : ∀ j, D₂ j → ℝ)
    (hmean : ∑ i, (Q₁ i).E (X₁ i) + ∑ j, (Q₂ j).E (X₂ j) ≤ 34698785)
    (hM₁ : ∀ i d, X₁ i d - (Q₁ i).E (X₁ i) ≤ 6830)
    (hM₂ : ∀ j d, X₂ j d - (Q₂ j).E (X₂ j) ≤ 6830)
    (hV : ∑ i, (Q₁ i).Var (X₁ i) + ∑ j, (Q₂ j).Var (X₂ j) ≤ 17413516453) :
    (piD Q₁).E (fun o => (piD Q₂).Pr fun φ => 36098785 ≤ ∑ i, X₁ i (o i) + ∑ j, X₂ j (φ j))
      ≤ 2.189 / 10 ^ 21 := by
  have h := bernstein_two_blocks Q₁ Q₂ X₁ X₂ (t := 1400000) hmean hM₁ hM₂ hV (by norm_num)
    (by norm_num) (by norm_num)
  have e : (34698785 : ℝ) + 1400000 = 36098785 := by norm_num
  rw [e] at h
  exact h.trans Bernstein.tail_T_le

end TwoBlocks

end FinProb

end Chain

end BernsteinCopy

/-! ## Terminal rows: tools -/

namespace Chain

namespace FinProb

variable {Ω : Type*} [Fintype Ω] (P : FinProb Ω)

/-- `E (X - c)² = Var X + (E X - c)²`. -/
theorem E_sq_sub (X : Ω → ℝ) (c : ℝ) :
    P.E (fun ω => (X ω - c) ^ 2) = P.Var X + (P.E X - c) ^ 2 := by
  unfold Var
  set μ := P.E X with hμ
  have hμ' : ∑ ω, P.w ω * X ω = μ := rfl
  have hs := P.sum_one
  have key : ∀ ω, P.w ω * (X ω - c) ^ 2
      = P.w ω * (X ω - μ) ^ 2 + 2 * (μ - c) * (P.w ω * X ω) - (2 * (μ - c) * μ - (μ - c) ^ 2) * P.w ω :=
    fun ω => by ring
  simp only [E, key, sum_add_distrib, sum_sub_distrib, ← mul_sum, hμ', hs]
  ring

theorem Var_le_E_sq_sub (X : Ω → ℝ) (c : ℝ) : P.Var X ≤ P.E (fun ω => (X ω - c) ^ 2) := by
  rw [E_sq_sub]
  nlinarith [sq_nonneg (P.E X - c)]

theorem Var_eq (X : Ω → ℝ) : P.Var X = P.E (fun ω => X ω ^ 2) - P.E X ^ 2 := by
  have h := P.E_sq_sub X 0
  simp only [sub_zero] at h
  linarith

theorem Var_const_mul (a : ℝ) (X : Ω → ℝ) : P.Var (fun ω => a * X ω) = a ^ 2 * P.Var X := by
  have h : (fun ω => (a * X ω - a * P.E X) ^ 2) = fun ω => a ^ 2 * (X ω - P.E X) ^ 2 :=
    funext fun ω => by ring
  unfold Var
  rw [E_const_mul, h, E_const_mul]

/-- Minkowski's inequality for two standard deviations, in squared form. -/
theorem Var_add_le (X Y : Ω → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hX : P.Var X ≤ a ^ 2)
    (hY : P.Var Y ≤ b ^ 2) : P.Var (fun ω => X ω + Y ω) ≤ (a + b) ^ 2 := by
  unfold Var at *
  rw [E_add]
  have hpt : ∀ ω, (X ω + Y ω - (P.E X + P.E Y)) ^ 2
      ≤ (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2 := by
    intro ω
    have e : (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2
        - (X ω + Y ω - (P.E X + P.E Y)) ^ 2
        = (b * (X ω - P.E X) - a * (Y ω - P.E Y)) ^ 2 / (a * b) := by
      field_simp
      ring
    have h0 : 0 ≤ (b * (X ω - P.E X) - a * (Y ω - P.E Y)) ^ 2 / (a * b) := by positivity
    linarith
  have h1 : 0 ≤ 1 + b / a := by positivity
  have h2 : 0 ≤ 1 + a / b := by positivity
  calc P.E (fun ω => (X ω + Y ω - (P.E X + P.E Y)) ^ 2)
      ≤ P.E (fun ω => (1 + b / a) * (X ω - P.E X) ^ 2 + (1 + a / b) * (Y ω - P.E Y) ^ 2) :=
        P.E_mono hpt
    _ = (1 + b / a) * P.E (fun ω => (X ω - P.E X) ^ 2)
          + (1 + a / b) * P.E (fun ω => (Y ω - P.E Y) ^ 2) := by
        rw [E_add, E_const_mul, E_const_mul]
    _ ≤ (1 + b / a) * a ^ 2 + (1 + a / b) * b ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hX h1) (mul_le_mul_of_nonneg_left hY h2)
    _ = (a + b) ^ 2 := by
        field_simp
        ring

theorem uniform_E {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X : Ω → ℝ) :
    (uniform Ω).E X = (∑ ω, X ω) / Fintype.card Ω := by
  simp only [E, uniform, ← mul_sum]
  ring

end FinProb

end Chain

namespace AkitaOffset

namespace C1

open OffsetDigit

/-! ### The packing map: `PᵀP = diag(w)` and the entry bound -/

/-- The packing coefficient of logical digit `a` in committed coordinate `p`. -/
def pc (a p : Fin 128) : ℤ := packCoef (a.val / 4) (a.val % 4) p.val

theorem pack_eq (l : Fin 128 → ℤ) (p : Fin 128) : pack l p = ∑ a : Fin 128, pc a p * l a := by
  unfold pack pc
  rw [← (finProdFinEquiv (m := 32) (n := 4)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
  have ht := t.isLt
  have hj := j.isLt
  have h1 : (j.val + 4 * t.val) / 4 = t.val := by omega
  have h2 : (j.val + 4 * t.val) % 4 = j.val := by omega
  have h3 : (finProdFinEquiv (t, j) : Fin (32 * 4)) = (⟨4 * t.val + j.val, by omega⟩ : Fin 128) :=
    Fin.ext (by simp [finProdFinEquiv]; omega)
  rw [h3]
  simp only [h1, h2, show 4 * t.val + j.val = j.val + 4 * t.val by omega]

/-- The first committed coordinate that reads logical digit `a`. -/
def pos1 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + 16 * (a.val % 4) else a.val / 4 + 48 + 16 * (a.val % 4)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second committed coordinate that reads logical digit `a`; equal to the first when
`a % 4 = 0`. -/
def pos2 (a : Fin 128) : Fin 128 :=
  ⟨(if a.val / 4 < 16 then a.val / 4 + (128 - 16 * (a.val % 4)) % 128
      else a.val / 4 + 48 - 16 * (a.val % 4)) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_supp : ∀ a p : Fin 128, p = pos1 a ∨ p = pos2 a ∨ pc a p = 0 := by decide +kernel

theorem pc_gram_supp : ∀ a b : Fin 128,
    pc a (pos1 a) * pc b (pos1 a) + (if pos2 a = pos1 a then 0 else pc a (pos2 a) * pc b (pos2 a))
      = if a = b then wLog a.val else 0 := by
  decide +kernel

/-- `PᵀP = diag(w)`: the columns of the packing map are orthogonal with squared norms `wLog`. -/
theorem pc_gram (a b : Fin 128) :
    ∑ p : Fin 128, pc a p * pc b p = if a = b then wLog a.val else 0 := by
  rw [← pc_gram_supp a b]
  by_cases h : pos2 a = pos1 a
  · simp only [h, ↓reduceIte, add_zero]
    refine Fintype.sum_eq_single (pos1 a) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp
    · exact absurd (h1.trans h) hp
    · rw [h1, zero_mul]
  · simp only [h, ↓reduceIte]
    refine Fintype.sum_eq_add (pos1 a) (pos2 a) (Ne.symm h) fun p hp => ?_
    rcases pc_supp a p with h1 | h1 | h1
    · exact absurd h1 hp.1
    · exact absurd h1 hp.2
    · rw [h1, zero_mul]

/-- Every committed coordinate reads at most two logical digits, each with coefficient `±1`. -/
theorem pc_abs : ∀ p : Fin 128, ∑ a : Fin 128, |pc a p| ≤ 2 := by
  decide +kernel

/-- The energy of one cell in logical digits: `‖pack l‖² = Σ w_a l_a²`. -/
theorem pack_sq_sum (l : Fin 128 → ℤ) :
    ∑ p, pack l p ^ 2 = ∑ a : Fin 128, wLog a.val * l a ^ 2 := by
  simp only [pack_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ b, ∑ p, pc a p * l a * (pc b p * l b)
      = (if a = b then wLog a.val else 0) * (l a * l b) := by
    intro b
    rw [← pc_gram a b, Finset.sum_mul]
    exact sum_congr rfl fun p _ => by ring
  simp only [h, ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ↓reduceIte]

theorem pack_abs_le {l : Fin 128 → ℤ} {B : ℤ} (h : ∀ a, |l a| ≤ B) (p : Fin 128) :
    |pack l p| ≤ 2 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (h 0)
  rw [pack_eq]
  calc |∑ a : Fin 128, pc a p * l a| ≤ ∑ a : Fin 128, |pc a p * l a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Fin 128, |pc a p| * B := sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (h a) (abs_nonneg _)
    _ = (∑ a : Fin 128, |pc a p|) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * B := mul_le_mul_of_nonneg_right (pc_abs p) hB

theorem energy_eq (n : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy n c = ((∑ m ∈ range n, ∑ a : Fin 128, wLog a.val * c m a ^ 2 : ℤ) : ℝ) := by
  unfold energy
  simp only [pack_sq_sum]

theorem wLog_sum : ∑ a : Fin 128, wLog a.val = 224 := by decide +kernel

theorem wLog_sq_sum : ∑ a : Fin 128, wLog a.val ^ 2 = 416 := by decide +kernel

theorem wLog_pos (j : ℕ) : 1 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem wLog_le (j : ℕ) : wLog j ≤ 2 := by
  unfold wLog
  split_ifs <;> norm_num

/-! ### Sums over the 64 response offsets -/

theorem half_64 : half 64 = 32 := by norm_num [half]

theorem even_64 : Even 64 := by decide

theorem sum_fin_offsets {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∑ o : Fin 64, g ((o.val : ℤ) - 32) = ∑ u ∈ offsets 64, g u := by
  have hn : ((32 : ℤ) - -32).toNat = 64 := by norm_num
  rw [offsets, half_64, Int.Ico_eq_finset_map, sum_map, hn, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun o _ => ?_
  simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
  exact congrArg g (by ring)

theorem off_mem (o : Fin 64) : ((o.val : ℤ) - 32) ∈ offsets 64 := by
  have h := o.isLt
  rw [offsets, half_64, mem_Ico]
  omega

end C1

end AkitaOffset

/-! ## The independent units of the energy of a base-64 stage input

completeness.md Lemma 7.9: the energy of `S_T` (and of `S_5`) is a sum of independent units, one
per coordinate of the tested value and one per field cell. -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-! ### Response units (D1, D2, D3 at base 64) -/

/-- The low digit of `x + u`, with `u = o - 32` the response offset. -/
def lowR (x : ℤ) (o : Fin 64) : ℝ := ((lowDigit 64 (x + ((o.val : ℤ) - 32)) : ℤ) : ℝ)

/-- The top digit of `x + u`. -/
def topR (x : ℤ) (o : Fin 64) : ℝ := ((top 64 (x + ((o.val : ℤ) - 32)) : ℤ) : ℝ)

/-- The unit of one response coordinate with logical weight `w`: `w (l² + t²)`. -/
def respUnit (w : ℝ) (x : ℤ) (o : Fin 64) : ℝ := w * (lowR x o ^ 2 + topR x o ^ 2)

theorem sum_lowR_sq (x : ℤ) : ∑ o : Fin 64, lowR x o ^ 2 = 21856 := by
  have h := twelve_mul_sum_lowDigit_sq even_64 (by norm_num) x
  have e := sum_fin_offsets (fun u => lowDigit 64 (x + u) ^ 2)
  have h' : ∑ o : Fin 64, lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 2 = 21856 := by
    rw [e]
    push_cast at h
    linarith
  unfold lowR
  exact_mod_cast h'

theorem sum_lowR_four (x : ℤ) : ∑ o : Fin 64, lowR x o ^ 4 = 13443616 := by
  have h0 : ∑ o : Fin 64, ((o.val : ℤ) - 32) ^ 4 = 13443616 := by decide +kernel
  have h' : ∑ o : Fin 64, lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 4 = 13443616 :=
    (sum_fin_offsets (fun u => lowDigit 64 (x + u) ^ 4)).trans
      ((sum_lowDigit even_64 (by norm_num) x (fun d => d ^ 4)).trans
        ((sum_fin_offsets (fun d => d ^ 4)).symm.trans h0))
  unfold lowR
  exact_mod_cast h'

theorem lowR_sq_le (x : ℤ) (o : Fin 64) : lowR x o ^ 2 ≤ 1024 := by
  have h := lowDigit_mem even_64 (by norm_num) (x + ((o.val : ℤ) - 32))
  rw [offsets, half_64, mem_Ico] at h
  have h' : lowDigit 64 (x + ((o.val : ℤ) - 32)) ^ 2 ≤ 1024 := by nlinarith [h.1, h.2]
  unfold lowR
  exact_mod_cast h'

theorem top_cases (x : ℤ) (o : Fin 64) :
    top 64 (x + ((o.val : ℤ) - 32)) = x / 64 ∨ top 64 (x + ((o.val : ℤ) - 32)) = x / 64 + 1 := by
  have hx : x = ((64 : ℕ) : ℤ) * (x / 64) + x % 64 := by
    have := Int.mul_ediv_add_emod x 64
    push_cast
    linarith
  exact top_add_offset_cases even_64 (by norm_num) hx (Int.emod_nonneg _ (by norm_num))
    (by push_cast; exact Int.emod_lt_of_pos _ (by norm_num)) (off_mem o)

theorem sum_top_sq_fin (x : ℤ) :
    ∑ o : Fin 64, top 64 (x + ((o.val : ℤ) - 32)) ^ 2
      = 64 * (x / 64) ^ 2 + x % 64 * (2 * (x / 64) + 1) := by
  have hx : x = ((64 : ℕ) : ℤ) * (x / 64) + x % 64 := by
    have := Int.mul_ediv_add_emod x 64
    push_cast
    linarith
  have h := sum_top_sq even_64 (by norm_num) hx (Int.emod_nonneg _ (by norm_num))
    (by push_cast; exact Int.emod_lt_of_pos _ (by norm_num))
  rw [sum_fin_offsets (fun u => top 64 (x + u) ^ 2), h]
  push_cast
  ring

/-- The quotient and remainder of `x` by 64 as reals. -/
theorem divmod_real (x : ℤ) :
    (x : ℝ) = 64 * ((x / 64 : ℤ) : ℝ) + ((x % 64 : ℤ) : ℝ) ∧ 0 ≤ ((x % 64 : ℤ) : ℝ)
      ∧ ((x % 64 : ℤ) : ℝ) ≤ 64 := by
  have h := Int.mul_ediv_add_emod x 64
  have h0 : 0 ≤ x % 64 := Int.emod_nonneg _ (by norm_num)
  have h1 : x % 64 < 64 := Int.emod_lt_of_pos _ (by norm_num)
  refine ⟨?_, by exact_mod_cast h0, by exact_mod_cast h1.le⟩
  have : (x : ℝ) = ((64 * (x / 64) + x % 64 : ℤ) : ℝ) := by rw [h]
  rw [this]
  push_cast
  ring

theorem topR_cases (x : ℤ) (o : Fin 64) :
    topR x o = ((x / 64 : ℤ) : ℝ) ∨ topR x o = ((x / 64 : ℤ) : ℝ) + 1 := by
  unfold topR
  rcases top_cases x o with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h]; push_cast; ring)

theorem sum_topR_sq (x : ℤ) :
    ∑ o : Fin 64, topR x o ^ 2
      = 64 * ((x / 64 : ℤ) : ℝ) ^ 2 + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) := by
  have h := sum_top_sq_fin x
  unfold topR
  exact_mod_cast h

/-- `|2⌊x/64⌋ + 1| ≤ 2|x|/64 + 1`. -/
theorem abs_two_floor (x : ℤ) :
    |2 * ((x / 64 : ℤ) : ℝ) + 1| ≤ 2 * |(x : ℝ)| / 64 + 1 := by
  obtain ⟨hx, h0, h1⟩ := divmod_real x
  rw [abs_le]
  constructor <;> linarith [le_abs_self (x : ℝ), neg_abs_le (x : ℝ)]

theorem uE64 (X : Fin 64 → ℝ) : (FinProb.uniform (Fin 64)).E X = (∑ o, X o) / 64 := by
  rw [FinProb.uniform_E, Fintype.card_fin]
  norm_num

theorem E_lowR_sq (x : ℤ) : (FinProb.uniform (Fin 64)).E (fun o => lowR x o ^ 2) = 683 / 2 := by
  rw [uE64, sum_lowR_sq]
  norm_num

theorem E_topR_sq (x : ℤ) : (FinProb.uniform (Fin 64)).E (fun o => topR x o ^ 2)
    = ((x / 64 : ℤ) : ℝ) ^ 2 + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) / 64 := by
  rw [uE64, sum_topR_sq]
  ring

theorem E_respUnit (w : ℝ) (x : ℤ) : (FinProb.uniform (Fin 64)).E (respUnit w x)
    = w * (683 / 2 + (((x / 64 : ℤ) : ℝ) ^ 2
        + ((x % 64 : ℤ) : ℝ) * (2 * ((x / 64 : ℤ) : ℝ) + 1) / 64)) := by
  unfold respUnit
  rw [FinProb.E_const_mul, FinProb.E_add, E_lowR_sq, E_topR_sq]

/-- Lemma 7.9 (1), one response unit: D1 and D2. -/
theorem respUnit_mean {w : ℝ} (hw : 0 ≤ w) (x : ℤ) :
    (FinProb.uniform (Fin 64)).E (respUnit w x) ≤ w * (1367 / 4 + (x : ℝ) ^ 2 / 4096) := by
  rw [E_respUnit]
  obtain ⟨hx, -, -⟩ := divmod_real x
  refine mul_le_mul_of_nonneg_left ?_ hw
  rw [hx]
  nlinarith [sq_nonneg (((x % 64 : ℤ) : ℝ) / 64 - 1 / 2)]

/-- Lemma 7.9 (3), one response unit: `l² ≤ 1024` and D3. -/
theorem respUnit_centered {w : ℝ} (hw : 0 ≤ w) (x : ℤ) (o : Fin 64) :
    respUnit w x o - (FinProb.uniform (Fin 64)).E (respUnit w x)
      ≤ w * (1367 / 2 + 2 * |(x : ℝ)| / 64) := by
  rw [E_respUnit]
  unfold respUnit
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ hw
  obtain ⟨-, h0, h1⟩ := divmod_real x
  have hl := lowR_sq_le x o
  have ha := abs_two_floor x
  set M := ((x / 64 : ℤ) : ℝ)
  set R := ((x % 64 : ℤ) : ℝ)
  have habs0 := abs_nonneg (2 * M + 1)
  have habs1 := le_abs_self (2 * M + 1)
  have habs2 := neg_abs_le (2 * M + 1)
  have hθ0 : 0 ≤ R / 64 := by positivity
  have hθ1 : R / 64 ≤ 1 := by linarith
  have ht : topR x o ^ 2 - (M ^ 2 + R * (2 * M + 1) / 64) ≤ |2 * M + 1| := by
    rcases topR_cases x o with h | h
    · rw [h]
      nlinarith
    · rw [h]
      nlinarith
  linarith

/-- Lemma 7.9 (2), one response unit: `sd(l² + t²) ≤ sd(l²) + |x|/64 + 1/2`. -/
theorem respUnit_var (w : ℝ) (x : ℤ) {rv : ℝ} (hrv0 : 0 < rv) (hrv : 373737 / 4 ≤ rv ^ 2) :
    (FinProb.uniform (Fin 64)).Var (respUnit w x)
      ≤ w ^ 2 * (rv + (|(x : ℝ)| / 64 + 1 / 2)) ^ 2 := by
  unfold respUnit
  rw [FinProb.Var_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg w)
  have hb : 0 < |(x : ℝ)| / 64 + 1 / 2 := by positivity
  refine FinProb.Var_add_le _ _ _ hrv0 hb ?_ ?_
  · rw [FinProb.Var_eq, E_lowR_sq]
    have h4 : (fun o => (lowR x o ^ 2) ^ 2) = fun o => lowR x o ^ 4 := funext fun o => by ring
    rw [h4, uE64, sum_lowR_four]
    linarith
  · set M := ((x / 64 : ℤ) : ℝ) with hM
    refine (FinProb.Var_le_E_sq_sub _ _ (M ^ 2 + M + 1 / 2)).trans ?_
    have ha := abs_two_floor x
    rw [← hM] at ha
    have hsq : (M + 1 / 2) ^ 2 ≤ (|(x : ℝ)| / 64 + 1 / 2) ^ 2 := by
      rw [← sq_abs (M + 1 / 2)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have e : |M + 1 / 2| = |2 * M + 1| / 2 := by
        rw [show 2 * M + 1 = 2 * (M + 1 / 2) by ring, abs_mul]
        norm_num
      rw [e]
      linarith
    refine (FinProb.E_le_of_le _ fun o => ?_).trans hsq
    rcases topR_cases x o with h | h
    · rw [h]
      apply le_of_eq
      ring
    · rw [h]
      apply le_of_eq
      ring

/-! ### Field units -/

/-- The energy of the six base-64 digits of one field coefficient, without its weight. -/
def f64 (v : Zq) : ℤ := ∑ d ∈ range 6, digit 64 6 (fieldRep 64 6 v) d ^ 2

/-- **Hypothesis (slice 11, field digits).** The exact first two moments and a bound on the
digit energy of a uniform element of `Z_q` at base 64 and depth 6
(`budget.field_stats(64, 6)`: `E f = 7340099066751/q = 1709.0000296`,
`Var f = 467173.4707`, and the sum of the per-digit maxima `5·1024 + 4`). -/
structure FieldLaw64 : Prop where
  sum : ∑ v : Zq, f64 v = 7340099066751
  sumSq : ∑ v : Zq, f64 v ^ 2 = 14550724254099567
  max : ∀ v : Zq, f64 v ≤ 5124

/-- The unit of one field coefficient with logical weight `w`. -/
def fieldUnit (w : ℝ) (v : Zq) : ℝ := w * (f64 v : ℝ)

theorem uEq (X : Zq → ℝ) : (FinProb.uniform Zq).E X = (∑ v, X v) / 4294967197 := by
  rw [FinProb.uniform_E, ZMod.card]
  norm_num [q]

theorem E_f64 (h : FieldLaw64) :
    (FinProb.uniform Zq).E (fun v => (f64 v : ℝ)) = 7340099066751 / 4294967197 := by
  rw [uEq]
  have e : ∑ v : Zq, (f64 v : ℝ) = 7340099066751 := by exact_mod_cast h.sum
  rw [e]

theorem E_fieldUnit (h : FieldLaw64) (w : ℝ) :
    (FinProb.uniform Zq).E (fieldUnit w) = w * (7340099066751 / 4294967197) := by
  unfold fieldUnit
  rw [FinProb.E_const_mul, E_f64 h]

theorem fieldUnit_centered (h : FieldLaw64) {w : ℝ} (hw : 0 ≤ w) (hw2 : w ≤ 2) (v : Zq) :
    fieldUnit w v - (FinProb.uniform Zq).E (fieldUnit w) ≤ 6830 := by
  rw [E_fieldUnit h]
  unfold fieldUnit
  have hm : (f64 v : ℝ) ≤ 5124 := by exact_mod_cast h.max v
  have h1 : w * (f64 v : ℝ) ≤ w * 5124 := mul_le_mul_of_nonneg_left hm hw
  nlinarith

theorem Var_fieldUnit (h : FieldLaw64) (w : ℝ) :
    (FinProb.uniform Zq).Var (fieldUnit w)
      = w ^ 2 * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) := by
  unfold fieldUnit
  rw [FinProb.Var_const_mul, FinProb.Var_eq, E_f64 h, uEq]
  have e : ∑ v : Zq, (f64 v : ℝ) ^ 2 = 14550724254099567 := by exact_mod_cast h.sumSq
  rw [e]

/-! ### The energy of a base-64 stage input as a sum of units -/

section Energy

variable {nR nF : ℕ}

theorem cells_resp (S : Wit nR nF (0 + 0)) (m : Fin nR) (e : Fin 2) (a : Fin 128) :
    cells lay5 noBin S (e.val + 2 * m.val) a = digit 64 2 (S.y m a) e.val := by
  have hm := m.isLt
  have he := e.isLt
  have h : e.val + 2 * m.val < nR * lay5.dr := by
    show e.val + 2 * m.val < nR * 2
    omega
  have h1 : (e.val + 2 * m.val) / 2 = m.val := by omega
  have h2 : (e.val + 2 * m.val) % 2 = e.val := by omega
  unfold cells
  rw [dite_eq_left_of_eq_true (eq_true h)]
  simp only [lay5, h1, h2, Fin.eta]

theorem cells_fld (S : Wit nR nF (0 + 0)) (f : Fin nF) (d : Fin 6) (a : Fin 128) :
    cells lay5 noBin S (nR * 2 + (d.val + 6 * f.val)) a
      = digit 64 6 (fieldRep 64 6 (S.fld f a)) d.val := by
  have hf := f.isLt
  have hd := d.isLt
  have h : ¬ nR * 2 + (d.val + 6 * f.val) < nR * lay5.dr := by
    show ¬ nR * 2 + (d.val + 6 * f.val) < nR * 2
    omega
  have h' : nR * 2 + (d.val + 6 * f.val) - nR * lay5.dr < nF * lay5.df := by
    show nR * 2 + (d.val + 6 * f.val) - nR * 2 < nF * 6
    omega
  have h1 : (nR * 2 + (d.val + 6 * f.val) - nR * 2) / 6 = f.val := by omega
  have h2 : (nR * 2 + (d.val + 6 * f.val) - nR * 2) % 6 = d.val := by omega
  unfold cells
  rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_left_of_eq_true (eq_true h')]
  simp only [lay5, h1, h2, Fin.eta]

theorem cells_zero (S : Wit nR nF (0 + 0)) (n : ℕ) (hn : nR * 2 + nF * 6 ≤ n) (a : Fin 128) :
    cells lay5 noBin S n a = 0 := by
  have h : ¬ n < nR * lay5.dr := by
    show ¬ n < nR * 2
    omega
  have h' : ¬ n - nR * lay5.dr < nF * lay5.df := by
    show ¬ n - nR * 2 < nF * 6
    omega
  unfold cells
  rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h'),
    dite_eq_right_of_eq_false (eq_false (Nat.not_lt_zero _))]

theorem digit2_zero (x : ℤ) : digit 64 2 x 0 = lowDigit 64 x := by
  simp [digit]

theorem digit2_one (x : ℤ) : digit 64 2 x 1 = top 64 x := by
  simp [digit]

/-- completeness.md Section 2.4 for a base-64 stage input: the physical energy is the weighted
sum of the squared logical digits, two per response coordinate and six per field coefficient. -/
theorem energy_lay5 (S : Wit nR nF (0 + 0)) (N : ℕ) (hN : nR * 2 + nF * 6 ≤ N) :
    energy N (cells lay5 noBin S)
      = ∑ p : Fin nR, ∑ a : Fin 128, (wLog a.val : ℝ)
          * (((lowDigit 64 (S.y p a) : ℤ) : ℝ) ^ 2 + ((top 64 (S.y p a) : ℤ) : ℝ) ^ 2)
        + ∑ f : Fin nF, ∑ a : Fin 128, (wLog a.val : ℝ) * (f64 (S.fld f a) : ℝ) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = nR * 2 + (nF * 6 + K) := ⟨N - (nR * 2 + nF * 6), by omega⟩
  rw [energy_eq, sum_range_add, sum_range_add]
  have h3 : ∑ x ∈ range K, ∑ a : Fin 128,
      wLog a.val * cells lay5 noBin S (nR * 2 + (nF * 6 + x)) a ^ 2 = 0 :=
    sum_eq_zero fun x _ => sum_eq_zero fun a _ => by
      rw [cells_zero S _ (by omega)]
      ring
  have h1 : ∑ n ∈ range (nR * 2), ∑ a : Fin 128, wLog a.val * cells lay5 noBin S n a ^ 2
      = ∑ p : Fin nR, ∑ a : Fin 128,
          wLog a.val * (lowDigit 64 (S.y p a) ^ 2 + top 64 (S.y p a) ^ 2) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells lay5 noBin S n a ^ 2) (nR * 2),
      ← (finProdFinEquiv (m := nR) (n := 2)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => ?_
    rw [Fin.sum_univ_two, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    have e0 : ((finProdFinEquiv (p, (0 : Fin 2)) : Fin (nR * 2)) : ℕ)
        = (0 : Fin 2).val + 2 * p.val := rfl
    have e1 : ((finProdFinEquiv (p, (1 : Fin 2)) : Fin (nR * 2)) : ℕ)
        = (1 : Fin 2).val + 2 * p.val := rfl
    rw [e0, e1, cells_resp, cells_resp]
    simp only [Fin.val_zero, Fin.val_one, digit2_zero, digit2_one]
    ring
  have h2 : ∑ n ∈ range (nF * 6), ∑ a : Fin 128,
      wLog a.val * cells lay5 noBin S (nR * 2 + n) a ^ 2
      = ∑ f : Fin nF, ∑ a : Fin 128, wLog a.val * f64 (S.fld f a) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun n => ∑ a : Fin 128, wLog a.val * cells lay5 noBin S (nR * 2 + n) a ^ 2) (nF * 6),
      ← (finProdFinEquiv (m := nF) (n := 6)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun f _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun a _ => ?_
    unfold f64
    rw [mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun d => wLog a.val * digit 64 6 (fieldRep 64 6 (S.fld f a)) d ^ 2) 6]
    refine sum_congr rfl fun d _ => ?_
    have e : ((finProdFinEquiv (f, d) : Fin (nF * 6)) : ℕ) = d.val + 6 * f.val := rfl
    rw [e, cells_fld]
  rw [h1, h2, h3]
  push_cast
  ring

end Energy

end C1

end AkitaOffset

/-! ## The energy tail of a base-64 stage input (completeness.md Lemma 7.9 with Bernstein) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-- The logical weight as a real. -/
def wR (k : Fin 128) : ℝ := ((wLog k.val : ℤ) : ℝ)

theorem wR_pos (k : Fin 128) : 1 ≤ wR k := by
  unfold wR
  exact_mod_cast wLog_pos k.val

theorem wR_le (k : Fin 128) : wR k ≤ 2 := by
  unfold wR
  exact_mod_cast wLog_le k.val

theorem wR_sum : ∑ k : Fin 128, wR k = 224 := by
  unfold wR
  exact_mod_cast wLog_sum

theorem wR_sq_sum : ∑ k : Fin 128, wR k ^ 2 = 416 := by
  unfold wR
  exact_mod_cast wLog_sq_sum

theorem sum_wR_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wR i.2 = n * 224 := by
  rw [Fintype.sum_prod_type]
  simp only [wR_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_wR_sq_prod (n : ℕ) : ∑ i : Fin n × Fin 128, wR i.2 ^ 2 = n * 416 := by
  rw [Fintype.sum_prod_type]
  simp only [wR_sq_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem sum_sq_prod {n : ℕ} (z : Fin n → Fin 128 → ℤ) :
    ∑ i : Fin n × Fin 128, (z i.1 i.2 : ℝ) ^ 2 = (normSq z : ℝ) := by
  rw [Fintype.sum_prod_type]
  unfold normSq
  push_cast
  rfl

theorem sq_le_normSq {n : ℕ} (z : Fin n → Fin 128 → ℤ) (i : Fin n × Fin 128) :
    (z i.1 i.2 : ℝ) ^ 2 ≤ (normSq z : ℝ) := by
  rw [← sum_sq_prod]
  exact Finset.single_le_sum (f := fun i : Fin n × Fin 128 => (z i.1 i.2 : ℝ) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ i)

/-- The field cells of the next stage input as one family of uniform coefficients: openings
(key `E_h`) first, then images (key `T_h`), as in `mkWit`. -/
def fldEquiv (nT nE : ℕ) : Offs nT 0 × Offs nE 0 ≃ (Fin (nE + nT) × Fin 128 → Zq) where
  toFun c := fun j =>
    (if h : j.1.val < nE then c.2.1 ⟨j.1.val, h⟩ else c.1.1 ⟨j.1.val - nE, by omega⟩) j.2
  invFun φ := ((fun t k => φ (⟨nE + t.val, by omega⟩, k), fun i => i.elim0),
    (fun e k => φ (⟨e.val, by omega⟩, k), fun i => i.elim0))
  left_inv c := by
    refine Prod.ext (Prod.ext ?_ (funext fun i => i.elim0)) (Prod.ext ?_ (funext fun i => i.elim0))
    · funext t k
      simp
    · funext e k
      simp
  right_inv φ := by
    funext j
    obtain ⟨f, k⟩ := j
    by_cases h : f.val < nE
    · simp [h]
    · have e : (⟨nE + (f.val - nE), by omega⟩ : Fin (nE + nT)) = f := Fin.ext (by simp; omega)
      simp [h, e]

theorem mkWit_fld {nR nT nE : ℕ} (y : Fin nR → Fin 128 → ℤ) (c : Offs nT 0 × Offs nE 0)
    (f : Fin (nE + nT)) (k : Fin 128) : (mkWit y c).fld f k = fldEquiv nT nE c (f, k) := rfl

/-- The energy of the next stage input as a sum of units: one per response coordinate, a
function of its offset, and one per field coefficient. -/
theorem stage_energy {nR nT nE : ℕ} (z : Fin nR → Fin 128 → ℤ) (N : ℕ)
    (hN : nR * 2 + (nE + nT) * 6 ≤ N) (c : Offs nT 0 × Offs nE 0)
    (o : Fin nR → Fin 128 → Fin 64) :
    energy N (cells lay5 noBin (mkWit (fun p k => z p k + (((o p k).val : ℤ) - 32)) c))
      = ∑ i : Fin nR × Fin 128, respUnit (wR i.2) (z i.1 i.2) (o i.1 i.2)
        + ∑ j : Fin (nE + nT) × Fin 128, fieldUnit (wR j.2) (fldEquiv nT nE c j) := by
  rw [energy_lay5 _ _ hN, Fintype.sum_prod_type, Fintype.sum_prod_type]
  rfl

/-- **completeness.md Lemma 7.9 and the Bernstein tail of Lemma 7.10**, for a base-64 stage
input with `nR` response elements and `nE + nT` field elements. Fix the response `z` with
`‖z‖² ≤ cap`. Over the uniform response offset and the uniform field cells, the energy exceeds
`m + t` with probability at most `exp(-t²/(2(V + M t/3)))`, where `m`, `V` and `M` bound the
mean, the variance sum and the centered units. `rv`, `lam` and `B` are rational stand-ins for
`√Var(l²)`, `√(4 cap/(416 nR))` and `√cap`. -/
theorem stage_tail (hF : FieldLaw64) {nR nT nE : ℕ} (z : Fin nR → Fin 128 → ℤ) (N : ℕ)
    (hN : nR * 2 + (nE + nT) * 6 ≤ N) {cap rv lam B m V M t : ℝ} (hz : (normSq z : ℝ) ≤ cap)
    (hrv0 : 0 < rv) (hrv : 373737 / 4 ≤ rv ^ 2) (hlam : 0 < lam) (hB0 : 0 ≤ B)
    (hB : cap ≤ B ^ 2) (hMr : 1367 + B / 16 ≤ M) (hMf : 6830 ≤ M)
    (hm : nR * 224 * (1367 / 4) + cap * (2 / 4096)
      + ((nE + nT : ℕ) : ℝ) * 224 * (7340099066751 / 4294967197) ≤ m)
    (hV : nR * 416 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
      + cap * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
      + ((nE + nT : ℕ) : ℝ) * 416
        * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) ≤ V)
    (hV0 : 0 < V) (ht : 0 ≤ t) :
    uPr ((Offs nT 0 × Offs nE 0) × (Fin nR → Fin 128 → Fin 64))
        (fun w => m + t ≤ energy N (cells lay5 noBin
          (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1)))
      ≤ Real.exp (-(t ^ 2) / (2 * (V + M * t / 3))) := by
  have hw0 : ∀ k, 0 ≤ wR k := fun k => zero_le_one.trans (wR_pos k)
  have hcap0 : 0 ≤ cap := by
    refine le_trans ?_ hz
    rw [← sum_sq_prod]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 < rv + 1 / 2 := by positivity
  have hmean : ∑ i : Fin nR × Fin 128, (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2))
      + ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).E (fieldUnit (wR j.2)) ≤ m := by
    have h1 : ∑ i : Fin nR × Fin 128,
        (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2))
        ≤ ∑ i : Fin nR × Fin 128, (wR i.2 * (1367 / 4) + (z i.1 i.2 : ℝ) ^ 2 * (2 / 4096)) :=
      sum_le_sum fun i _ => by
        refine (respUnit_mean (hw0 i.2) _).trans ?_
        have h2 := wR_le i.2
        have h3 := sq_nonneg (z i.1 i.2 : ℝ)
        nlinarith
    have h2 : ∑ i : Fin nR × Fin 128, (wR i.2 * (1367 / 4) + (z i.1 i.2 : ℝ) ^ 2 * (2 / 4096))
        = nR * 224 * (1367 / 4) + (normSq z : ℝ) * (2 / 4096) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_wR_prod, sum_sq_prod]
    have h3 : ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).E (fieldUnit (wR j.2))
        = ((nE + nT : ℕ) : ℝ) * 224 * (7340099066751 / 4294967197) := by
      simp only [E_fieldUnit hF]
      rw [← sum_mul, sum_wR_prod]
    have h4 : (normSq z : ℝ) * (2 / 4096) ≤ cap * (2 / 4096) :=
      mul_le_mul_of_nonneg_right hz (by norm_num)
    linarith
  have hM₁ : ∀ (i : Fin nR × Fin 128) (d : Fin 64), respUnit (wR i.2) (z i.1 i.2) d
      - (FinProb.uniform (Fin 64)).E (respUnit (wR i.2) (z i.1 i.2)) ≤ M := by
    intro i d
    refine (respUnit_centered (hw0 i.2) _ d).trans ?_
    have habs : |(z i.1 i.2 : ℝ)| ≤ B :=
      abs_le_of_sq_le_sq ((sq_le_normSq z i).trans (hz.trans hB)) hB0
    have h1 : wR i.2 * (1367 / 2 + 2 * |(z i.1 i.2 : ℝ)| / 64) ≤ 2 * (1367 / 2 + 2 * B / 64) :=
      mul_le_mul (wR_le i.2) (by linarith) (by positivity) (by norm_num)
    linarith
  have hM₂ : ∀ (j : Fin (nE + nT) × Fin 128) (d : Zq),
      fieldUnit (wR j.2) d - (FinProb.uniform Zq).E (fieldUnit (wR j.2)) ≤ M :=
    fun j d => (fieldUnit_centered hF (hw0 j.2) (wR_le j.2) d).trans hMf
  have hVar : ∑ i : Fin nR × Fin 128, (FinProb.uniform (Fin 64)).Var (respUnit (wR i.2) (z i.1 i.2))
      + ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).Var (fieldUnit (wR j.2)) ≤ V := by
    have h1 : ∑ i : Fin nR × Fin 128,
        (FinProb.uniform (Fin 64)).Var (respUnit (wR i.2) (z i.1 i.2))
        ≤ ∑ i : Fin nR × Fin 128, (wR i.2 ^ 2 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (z i.1 i.2 : ℝ) ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)) :=
      sum_le_sum fun i _ => by
        refine (respUnit_var (wR i.2) (z i.1 i.2) hrv0 hrv).trans ?_
        have hsq : |(z i.1 i.2 : ℝ)| ^ 2 = (z i.1 i.2 : ℝ) ^ 2 := sq_abs _
        rw [← hsq]
        set a := |(z i.1 i.2 : ℝ)| with ha
        have ha0 : 0 ≤ a := abs_nonneg _
        have hw4 : wR i.2 ^ 2 ≤ 4 := by nlinarith [wR_le i.2, hw0 i.2]
        have hA : 0 ≤ a ^ 2 / lam := by positivity
        have hal : a ≤ (lam + a ^ 2 / lam) / 2 := by
          have e : (lam + a ^ 2 / lam) / 2 - a = (a - lam) ^ 2 / (2 * lam) := by
            field_simp
            ring
          have h0 : 0 ≤ (a - lam) ^ 2 / (2 * lam) := by positivity
          linarith
        have t1 : wR i.2 ^ 2 * a ≤ wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2) :=
          mul_le_mul_of_nonneg_left hal (sq_nonneg _)
        have t2 : wR i.2 ^ 2 * (a ^ 2 / lam) ≤ 4 * (a ^ 2 / lam) :=
          mul_le_mul_of_nonneg_right hw4 hA
        have t3 : wR i.2 ^ 2 * a ^ 2 ≤ 4 * a ^ 2 := mul_le_mul_of_nonneg_right hw4 (sq_nonneg a)
        have t4 : 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * a)
            ≤ 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2)) :=
          mul_le_mul_of_nonneg_left t1 (by positivity)
        have t5 : (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * (a ^ 2 / lam))
            ≤ (rv + 1 / 2) / 64 * (4 * (a ^ 2 / lam)) :=
          mul_le_mul_of_nonneg_left t2 (by positivity)
        have e1 : wR i.2 ^ 2 * (rv + (a / 64 + 1 / 2)) ^ 2
            = wR i.2 ^ 2 * (rv + 1 / 2) ^ 2 + 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * a)
              + wR i.2 ^ 2 * a ^ 2 / 4096 := by ring
        have e2 : 2 * (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * ((lam + a ^ 2 / lam) / 2))
            = wR i.2 ^ 2 * ((rv + 1 / 2) * lam / 64)
              + (rv + 1 / 2) / 64 * (wR i.2 ^ 2 * (a ^ 2 / lam)) := by ring
        have e3 : a ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
            = (rv + 1 / 2) / 64 * (4 * (a ^ 2 / lam)) + 4 * a ^ 2 / 4096 := by
          field_simp
        rw [e1, e3]
        linarith
    have h2 : ∑ i : Fin nR × Fin 128, (wR i.2 ^ 2 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (z i.1 i.2 : ℝ) ^ 2 * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096))
        = nR * 416 * ((rv + 1 / 2) ^ 2 + (rv + 1 / 2) * lam / 64)
          + (normSq z : ℝ) * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_wR_sq_prod, sum_sq_prod]
    have h3 : ∑ j : Fin (nE + nT) × Fin 128, (FinProb.uniform Zq).Var (fieldUnit (wR j.2))
        = ((nE + nT : ℕ) : ℝ) * 416
          * (14550724254099567 / 4294967197 - (7340099066751 / 4294967197) ^ 2) := by
      simp only [Var_fieldUnit hF]
      rw [← sum_mul, sum_wR_sq_prod]
    have h4 : (normSq z : ℝ) * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096)
        ≤ cap * (4 * (rv + 1 / 2) / (64 * lam) + 4 / 4096) :=
      mul_le_mul_of_nonneg_right hz (by positivity)
    linarith
  have hM0 : 0 ≤ M := le_trans (by norm_num) hMf
  have hb := FinProb.bernstein_two_blocks
    (fun _ : Fin nR × Fin 128 => FinProb.uniform (Fin 64))
    (fun _ : Fin (nE + nT) × Fin 128 => FinProb.uniform Zq)
    (fun i => respUnit (wR i.2) (z i.1 i.2)) (fun j => fieldUnit (wR j.2))
    hmean hM₁ hM₂ hVar hV0 hM0 ht
  rw [FinProb.piD_uniform, FinProb.piD_uniform] at hb
  have hp := FinProb.Pr_prod (FinProb.uniform (Fin nR × Fin 128 → Fin 64))
    (fun _ => FinProb.uniform (Fin (nE + nT) × Fin 128 → Zq))
    (fun w => m + t ≤ ∑ i : Fin nR × Fin 128, respUnit (wR i.2) (z i.1 i.2) (w.1 i)
      + ∑ j : Fin (nE + nT) × Fin 128, fieldUnit (wR j.2) (w.2 j))
  rw [FinProb.prod_uniform, FinProb.uniform_Pr, uniformPr_eq_uPr] at hp
  have hfin := hp.trans_le hb
  refine le_trans (le_of_eq ?_) hfin
  rw [← (bal_equiv ((Equiv.prodComm _ _).trans (Equiv.prodCongr
    (Equiv.curry (Fin nR) (Fin 128) (Fin 64)).symm (fldEquiv nT nE)))).uPr]
  refine uPr_congr fun w => ?_
  rw [stage_energy z N hN]
  rfl

/-- completeness-v2.md Section 7.6: for every `z_5` with `‖z_5‖² ≤ cap_L5 = 1,603,011,704`,
`Pr[E(S_T) > 36,098,785] ≤ 2.189·10⁻²¹` over the response offset and the field cells of `S_T`.
Here `m* ≤ 34,698,785`, `V_T ≤ 17,413,516,453` and `M_T ≤ 6,830`. -/
theorem entryT (hF : FieldLaw64) (z : Fin 128 → Fin 128 → ℤ) (hz : normSq z ≤ 1603011704) :
    uPr ((Offs 56 0 × Offs 7 0) × (Fin 128 → Fin 128 → Fin 64))
        (fun w => 36098785 < ET (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1))
      ≤ 2.189 / 10 ^ 21 := by
  have hz' : (normSq z : ℝ) ≤ 1603011704 := by exact_mod_cast hz
  have h := stage_tail hF (nT := 56) (nE := 7) z 640 (by norm_num) (cap := 1603011704)
    (rv := 305670165374379 / 1000000000000) (lam := 86753439 / 250000) (B := 40038)
    (m := 34698785) (V := 17413516453) (M := 6830) (t := 1400000) hz' (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (uPr_mono fun w hw => ?_) (h.trans Bernstein.tail_T_le)
  have e : (34698785 : ℝ) + 1400000 = 36098785 := by norm_num
  rw [e]
  exact hw.le

/-- The mean bound `μ_5` of completeness-v2.md Section 7.4 as an exact rational,
`44,476,455.4656…`: `57,344·341.5 + 14,336 + 64·224·E f_64 + 2·cap_L4/4096`. -/
def mu5 : ℝ :=
  256 * 224 * (1367 / 4) + 776026197 * (2 / 4096) + 64 * 224 * (7340099066751 / 4294967197)

/-- completeness-v2.md Section 7.4, energy: for every `z_4` with
`‖z_4‖² ≤ cap_L4 = 776,026,197` and every `e5 ≥ μ_5 + 572,607`, `Pr[E(S_5) > e5]` is at most
the Bernstein tail at `V_5 ≤ 22,595,696,813`, `M_5 ≤ 6,830`, `δ_5 = 572,607`. -/
theorem entry5 (hF : FieldLaw64) (z : Fin 256 → Fin 128 → ℤ) (hz : normSq z ≤ 776026197)
    {e5 : ℝ} (he5 : mu5 + 572607 ≤ e5) :
    uPr ((Offs 56 0 × Offs 8 0) × (Fin 256 → Fin 128 → Fin 64))
        (fun w => e5 < E5 (mkWit (fun p k => z p k + (((w.2 p k).val : ℤ) - 32)) w.1))
      ≤ Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3))) := by
  have hz' : (normSq z : ℝ) ≤ 776026197 := by exact_mod_cast hz
  have h := stage_tail hF (nT := 56) (nE := 8) z 896 (by norm_num) (cap := 776026197)
    (rv := 305670165374379 / 1000000000000) (lam := 10670421 / 62500) (B := 27858)
    (m := mu5) (V := 22595696813) (M := 6830) (t := 572607) hz' (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by unfold mu5; norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (uPr_mono fun w hw => ?_) h
  exact he5.trans hw.le

end C1

end AkitaOffset

/-! ## Terminal acceptance (completeness.md Lemma 7.8) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-! ### Masks have 31 entries `±1` -/

theorem signedMask_abs_sum {n : ℕ} (S : Finset (Fin n)) (σ : ℕ) :
    ∑ i, |signedMask S σ i| = (#S : ℤ) := by
  have h : ∀ i, |signedMask S σ i| = if i ∈ S then 1 else 0 := by
    intro i
    unfold signedMask
    split_ifs <;> simp
  simp only [h]
  rw [Finset.sum_boole]
  simp

theorem card_colexSet_le (n m r : ℕ) : #(colexSet n m r) ≤ m := by
  unfold colexSet
  split_ifs with h
  · have hmem : (colexSets n m).orderEmbOfFin rfl ⟨r, h⟩
        ∈ (powersetCard m (univ : Finset (Fin n))).map toColex.toEmbedding :=
      Finset.orderEmbOfFin_mem (colexSets n m) rfl ⟨r, h⟩
    obtain ⟨S, hS, hSe⟩ := mem_map.1 hmem
    rw [← hSe]
    exact (mem_powersetCard.1 hS).2.le
  · simp

theorem mask31_abs_sum (cand : ℕ) : ∑ i, |mask31 cand i| ≤ 31 := by
  unfold mask31
  rw [signedMask_abs_sum]
  exact_mod_cast card_colexSet_le 128 31 _

theorem poolMasks_mask {F : Filter} {n W : ℕ} {pool : Fin n → Fin (2 ^ 130)}
    {m : Fin W → Fin 128 → ℤ} (h : poolMasks F W pool = some m) (r : Fin W) :
    ∃ cand, m r = mask31 cand := by
  unfold poolMasks at h
  split_ifs at h with hW
  obtain rfl := Option.some.inj h
  exact ⟨_, rfl⟩

/-! ### The response is small -/

theorem negMul_abs_le {d : ℕ} (c s : Fin d → ℤ) {B : ℤ} (hs : ∀ j, |s j| ≤ B) (k : Fin d) :
    |negMul c s k| ≤ (∑ i, |c i|) * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hs k)
  unfold negMul
  rw [Finset.sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin d,
      |if (i.val + j.val) % d = k.val then
          (if i.val + j.val < d then c i * s j else -(c i * s j)) else 0|
        ≤ if (i.val + j.val) % d = k.val then |c i| * B else 0 := by
    intro j
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
    · rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left (hs j) (abs_nonneg _)
    · simp
  refine (sum_le_sum fun j _ => hterm j).trans ?_
  rw [← Finset.sum_filter, sum_const, nsmul_eq_mul]
  have hcard : #(univ.filter fun j : Fin d => (i.val + j.val) % d = k.val) ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    simp only [mem_filter, mem_univ, true_and] at ha hb
    have h : (i.val + a.val) % d = (i.val + b.val) % d := ha.trans hb.symm
    have h' : a.val % d = b.val % d := Nat.ModEq.add_left_cancel' i.val h
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h'
    exact Fin.ext h'
  have hc : (#(univ.filter fun j : Fin d => (i.val + j.val) % d = k.val) : ℤ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith [mul_nonneg (abs_nonneg (c i)) hB]

theorem foldZ_abs_le {R P : ℕ} (masks : Fin R → Fin 128 → ℤ)
    (hm : ∀ r, ∃ cand, masks r = mask31 cand) (c : ℕ → Fin 128 → ℤ) (hc : ∀ n j, |c n j| ≤ 32)
    (p : Fin P) (k : Fin 128) : |foldZ masks c p k| ≤ R * 1984 := by
  unfold foldZ
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h : ∀ r : Fin R, |negMul (masks r) (pack (c (r.val * P + p.val))) k| ≤ 1984 := by
    intro r
    obtain ⟨cand, hr⟩ := hm r
    rw [hr]
    refine (negMul_abs_le _ _ (B := 64) (fun j => ?_) k).trans ?_
    · have := pack_abs_le (hc (r.val * P + p.val)) j
      linarith
    · have := mask31_abs_sum cand
      linarith
  refine (sum_le_sum fun r _ => h r).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Legal stage inputs have digits in `[-32, 32]` -/

theorem lowDigit_abs (x : ℤ) : |lowDigit 64 x| ≤ 32 := by
  have h := lowDigit_mem even_64 (by norm_num) x
  rw [offsets, half_64, mem_Ico] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem top_bound {x B B' : ℤ} (h : -B ≤ x ∧ x ≤ B) (hB : B + 32 ≤ 64 * B') :
    -B' ≤ top 64 x ∧ top 64 x ≤ B' := by
  rw [top_eq (by norm_num), half_64]
  push_cast
  constructor <;> omega

theorem fieldRep_bound (b δ : ℕ) (v : Zq) :
    -4294967296 ≤ fieldRep b δ v ∧ fieldRep b δ v ≤ 4294967296 := by
  have h : v.val < 4294967197 := ZMod.val_lt v
  have hq : ((q : ℕ) : ℤ) = 4294967197 := by norm_num [q]
  unfold fieldRep
  rw [hq]
  split_ifs <;> constructor <;> omega

theorem top5_abs {x : ℤ} (h : -4294967296 ≤ x ∧ x ≤ 4294967296) : |(top 64)^[5] x| ≤ 32 := by
  have h1 := top_bound h (B' := 67108865) (by norm_num)
  have h2 := top_bound h1 (B' := 1048577) (by norm_num)
  have h3 := top_bound h2 (B' := 16385) (by norm_num)
  have h4 := top_bound h3 (B' := 257) (by norm_num)
  have h5 := top_bound h4 (B' := 5) (by norm_num)
  show |top 64 (top 64 (top 64 (top 64 (top 64 x))))| ≤ 32
  rw [abs_le]
  constructor <;> linarith [h5.1, h5.2]

theorem digit6_abs (v : Zq) (d : ℕ) : |digit 64 6 (fieldRep 64 6 v) d| ≤ 32 := by
  unfold digit
  split_ifs
  · exact lowDigit_abs _
  · exact top5_abs (fieldRep_bound 64 6 v)

theorem cells_abs_le {nR nF : ℕ} (S : Wit nR nF (0 + 0)) (hy : InRange (-2080) 2015 S.y)
    (n : ℕ) (j : Fin 128) : |cells lay5 noBin S n j| ≤ 32 := by
  by_cases h1 : n < nR * 2
  · obtain ⟨m, hm, e, he, rfl⟩ : ∃ m < nR, ∃ e < 2, n = e + 2 * m :=
      ⟨n / 2, by omega, n % 2, by omega, by omega⟩
    rw [show cells lay5 noBin S (e + 2 * m) j = digit 64 2 (S.y ⟨m, hm⟩ j) e from
      cells_resp S ⟨m, hm⟩ ⟨e, he⟩ j]
    interval_cases e
    · rw [digit2_zero]
      exact lowDigit_abs _
    · rw [digit2_one, top_eq (by norm_num), half_64]
      have h := hy ⟨m, hm⟩ j
      push_cast
      rw [abs_le]
      constructor <;> omega
  · by_cases h2 : n < nR * 2 + nF * 6
    · obtain ⟨f, hf, d, hd, rfl⟩ : ∃ f < nF, ∃ d < 6, n = nR * 2 + (d + 6 * f) :=
        ⟨(n - nR * 2) / 6, by omega, (n - nR * 2) % 6, by omega, by omega⟩
      rw [show cells lay5 noBin S (nR * 2 + (d + 6 * f)) j
        = digit 64 6 (fieldRep 64 6 (S.fld ⟨f, hf⟩ j)) d from cells_fld S ⟨f, hf⟩ ⟨d, hd⟩ j]
      exact digit6_abs _ _
    · rw [cells_zero S n (by omega)]
      norm_num

/-! ### The payload fits -/

theorem riceBits_le (z : Fin 128 → Fin 128 → ℤ) (hn : normSq z ≤ 1135350370) :
    riceBits z ≤ 8 * 24576 := by
  have key : ∀ p k, (67328 : ℤ) * (((if 0 ≤ z p k then (2 * z p k).toNat
      else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ) ≤ 69169 + z p k ^ 2 := by
    intro p k
    split_ifs with h0
    · have h1 : (((2 * z p k).toNat / 256 : ℕ) : ℤ) * 256 ≤ 2 * z p k := by
        have := Nat.div_mul_le_self (2 * z p k).toNat 256
        have e : (((2 * z p k).toNat : ℕ) : ℤ) = 2 * z p k := Int.toNat_of_nonneg (by linarith)
        rw [← e]
        exact_mod_cast this
      nlinarith [sq_nonneg (z p k - 263)]
    · have h1 : (((-2 * z p k - 1).toNat / 256 : ℕ) : ℤ) * 256 ≤ -2 * z p k - 1 := by
        have := Nat.div_mul_le_self (-2 * z p k - 1).toNat 256
        have e : (((-2 * z p k - 1).toNat : ℕ) : ℤ) = -2 * z p k - 1 :=
          Int.toNat_of_nonneg (by omega)
        rw [← e]
        exact_mod_cast this
      nlinarith [sq_nonneg (z p k + 263)]
  have h2 : (67328 : ℤ) * ((∑ p : Fin 128, ∑ k : Fin 128,
      (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ)
      ≤ 16384 * 69169 + normSq z := by
    calc (67328 : ℤ) * ((∑ p : Fin 128, ∑ k : Fin 128,
          (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ)
        = ∑ p : Fin 128, ∑ k : Fin 128, (67328 : ℤ) * (((if 0 ≤ z p k then (2 * z p k).toNat
            else (-2 * z p k - 1).toNat) / 256 : ℕ) : ℤ) := by
          push_cast
          simp only [mul_sum]
      _ ≤ ∑ p : Fin 128, ∑ k : Fin 128, (69169 + z p k ^ 2) :=
          sum_le_sum fun p _ => sum_le_sum fun k _ => key p k
      _ = 16384 * 69169 + normSq z := by
          unfold normSq
          simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have h3 : riceBits z = 147456 + ∑ p : Fin 128, ∑ k : Fin 128,
      (if 0 ≤ z p k then (2 * z p k).toNat else (-2 * z p k - 1).toNat) / 256 := by
    unfold riceBits
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h3]
  omega

/-- **completeness.md Lemma 7.8.** For a legal `S_T`, a terminal attempt whose pool gives five
masks and whose response passes the cap `‖z_T‖² ≤ 1,135,350,370` is admitted: every coordinate
has magnitude at most `5·31·64 = 9,920 < 2^15`, and the Rice payload is at most
`147,456 + 33,694` bits. -/
theorem admT_of_cap (F : Filter) (s : St 6) (hs : Legal6 s) (a : At 6)
    (m : Fin 5 → Fin 128 → ℤ) (hm : poolMasks F 5 a = some m)
    (hcap : normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : admT F s a := by
  refine ⟨m, hm, fun p k => ?_, riceBits_le _ hcap, hcap⟩
  have h := foldZ_abs_le m (poolMasks_mask hm) (cells lay5 noBin s) (cells_abs_le s hs) p k
  rw [abs_le] at h
  push_cast at h
  constructor <;> linarith [h.1, h.2]

/-! ### The Markov identity on the inner set (completeness.md Section 2.3) -/

/-- The masks of weight 31: entries in `{0, ±1}`, exactly 31 of them nonzero. -/
def Shell31 (c : Fin 128 → ℤ) : Prop :=
  (∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1) ∧ #(univ.filter fun i => c i ≠ 0) = 31

/-- A family of masks with mean zero and second-moment matrix `(31/128)·Id`
(`admissionlaw/orbit.md` line 16; archive `proof.md`, "Why the outer family is exactly
isotropic", applied to the inner level set). -/
structure Isotropic (I : Finset (Fin 128 → ℤ)) : Prop where
  mean : ∀ i, ∑ c ∈ I, c i = 0
  cross : ∀ i j, i ≠ j → ∑ c ∈ I, c i * c j = 0
  diag : ∀ i, 128 * ∑ c ∈ I, c i ^ 2 = #I * 31

/-- The sampling law of one attempt with a pool of `n` candidates and `W` masks, relative to a
set `I` of masks (archive `proof.md`, "Why the paper's inputs satisfy the assumptions", last
paragraph; `orbit.md` lines 12 to 16): the event `G` that the pool gives `W` masks, all in `I`,
has probability at least `g`, and on `G` the masks are independent and uniform on `I`. Stated as
one inequality: `Pr[G and A(masks)] ≥ g · Pr_{I^W}[A]` for every event `A`. -/
def PoolLaw (F : Filter) (I : Finset (Fin 128 → ℤ)) (W n : ℕ) (g : ℝ) : Prop :=
  ∀ A : (Fin W → Fin 128 → ℤ) → Prop,
    g * (#((Fintype.piFinset fun _ : Fin W => I).filter A) : ℝ)
      ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)

/-- **Hypothesis (slice 3, challenge filter).** The inner set `I = {ρ < 13 − 351·2^-48}` of the
shell is nonempty and isotropic, and for every filter between the two level sets one attempt
with a pool of `n` candidates has the sampling law above with constant `g`. -/
def MaskLaw (W n : ℕ) (g : ℝ) : Prop :=
  ∃ I : Finset (Fin 128 → ℤ), (∀ c, c ∈ I ↔ Shell31 c ∧ Inner c) ∧ I.Nonempty ∧ Isotropic I ∧
    ∀ F : Filter, PoolLaw F I W n g

/-- The signed shift of `s` by `i` positions in `ℤ[X]/(X^128 + 1)`. -/
def shiftT (s : Fin 128 → ℤ) (i k : Fin 128) : ℤ :=
  ∑ j : Fin 128, if (i.val + j.val) % 128 = k.val then
    (if i.val + j.val < 128 then s j else -s j) else 0

theorem negMul_eq (c s : Fin 128 → ℤ) (k : Fin 128) :
    negMul c s k = ∑ i, c i * shiftT s i k := by
  unfold negMul shiftT
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem sum_sq_of_injective {f : Fin 128 → Fin 128} (hf : Function.Injective f)
    (a : Fin 128 → ℤ) :
    ∑ k, (∑ j, if f j = k then a j else 0) * (∑ j, if f j = k then a j else 0)
      = ∑ j, a j * a j := by
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have h : ∀ k, ∑ j', (if f j = k then a j else 0) * (if f j' = k then a j' else 0)
      = if f j = k then a j * ∑ j', (if f j' = k then a j' else 0) else 0 := by
    intro k
    split_ifs
    · rw [mul_sum]
    · simp
  simp only [h, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_eq_single j (fun b _ hb => by
    have : f b ≠ f j := fun h => hb (hf h)
    simp [this]) (by simp)]
  simp

theorem shiftT_sq_sum (s : Fin 128 → ℤ) (i : Fin 128) :
    ∑ k, shiftT s i k * shiftT s i k = ∑ j, s j * s j := by
  have hf : Function.Injective fun j : Fin 128 =>
      (⟨(i.val + j.val) % 128, Nat.mod_lt _ (by norm_num)⟩ : Fin 128) := by
    intro a b hab
    have h : (i.val + a.val) % 128 = (i.val + b.val) % 128 := Fin.mk.inj hab
    have ha := a.isLt
    have hb := b.isLt
    exact Fin.ext (by omega)
  have h := sum_sq_of_injective hf fun j => if i.val + j.val < 128 then s j else -s j
  have e1 : ∀ k : Fin 128, shiftT s i k
      = ∑ j : Fin 128, if (⟨(i.val + j.val) % 128, Nat.mod_lt _ (by norm_num)⟩ : Fin 128) = k
          then (if i.val + j.val < 128 then s j else -s j) else 0 := by
    intro k
    unfold shiftT
    refine sum_congr rfl fun j _ => ?_
    simp only [Fin.ext_iff]
  simp only [e1]
  rw [h]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem iso_mean_row {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (s : Fin 128 → ℤ)
    (k : Fin 128) : ∑ c ∈ I, negMul c s k = 0 := by
  simp only [negMul_eq]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, hI.mean, zero_mul, sum_const_zero]

/-- One row: `Σ_{c ∈ I} ‖c·s‖² = 31·|I|·‖s‖²`. -/
theorem iso_row {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (s : Fin 128 → ℤ) :
    ∑ c ∈ I, ∑ k, negMul c s k * negMul c s k = #I * 31 * ∑ j, s j * s j := by
  have h1 : ∀ c : Fin 128 → ℤ, ∑ k, negMul c s k * negMul c s k
      = ∑ i, ∑ i', c i * c i' * ∑ k, shiftT s i k * shiftT s i' k := by
    intro c
    simp only [negMul_eq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i' _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp only [h1]
  have h2 : ∑ c ∈ I, ∑ i, ∑ i', c i * c i' * ∑ k, shiftT s i k * shiftT s i' k
      = ∑ i, ∑ i', (∑ c ∈ I, c i * c i') * ∑ k, shiftT s i k * shiftT s i' k := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact sum_congr rfl fun i' _ => (Finset.sum_mul _ _ _).symm
  rw [h2]
  have h3 : ∀ i : Fin 128, ∑ i', (∑ c ∈ I, c i * c i') * ∑ k, shiftT s i k * shiftT s i' k
      = (∑ c ∈ I, c i ^ 2) * ∑ j, s j * s j := by
    intro i
    rw [Finset.sum_eq_single i (fun i' _ h => by rw [hI.cross i i' (Ne.symm h), zero_mul])
      (by simp), shiftT_sq_sum]
    simp only [sq]
  simp only [h3]
  rw [← Finset.sum_mul]
  have h4 : (128 : ℤ) * ∑ i : Fin 128, ∑ c ∈ I, c i ^ 2 = 128 * (#I * 31) := by
    rw [mul_sum]
    simp only [hI.diag, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h5 : ∑ i : Fin 128, ∑ c ∈ I, c i ^ 2 = #I * 31 := by linarith
  rw [h5]

theorem pi_sum_single {W : ℕ} (I : Finset (Fin 128 → ℤ)) (g : (Fin 128 → ℤ) → ℤ) (r : Fin W) :
    (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), g (m r)
      = (#I : ℤ) ^ W * ∑ c ∈ I, g c := by
  cases W with
  | zero => exact r.elim0
  | succ W' =>
    have h := Finset.prod_univ_sum (fun _ : Fin (W' + 1) => I)
      (fun i c => if i = r then g c else 1)
    have h1 : ∀ m : Fin (W' + 1) → Fin 128 → ℤ,
        ∏ i, (if i = r then g (m i) else 1) = g (m r) := fun m => by
      rw [Finset.prod_ite_eq' univ r fun i => g (m i)]
      simp
    simp only [h1] at h
    rw [← h]
    have h2 : ∀ i : Fin (W' + 1), ∑ c ∈ I, (if i = r then g c else (1 : ℤ))
        = Function.update (fun _ => (#I : ℤ)) r (∑ c ∈ I, g c) i := by
      intro i
      by_cases hi : i = r
      · subst hi
        simp
      · simp [hi]
    simp only [h2]
    rw [Finset.prod_update_of_mem (mem_univ r), prod_const, Finset.card_univ_sdiff,
      Fintype.card_fin, card_singleton, Nat.add_sub_cancel]
    ring

theorem pi_sum_pair_zero {W : ℕ} (I : Finset (Fin 128 → ℤ)) (g h : (Fin 128 → ℤ) → ℤ)
    {r r' : Fin W} (hr : r ≠ r') (hg : ∑ c ∈ I, g c = 0) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), g (m r) * h (m r') = 0 := by
  have hp := Finset.prod_univ_sum (fun _ : Fin W => I)
    (fun i c => (if i = r then g c else 1) * (if i = r' then h c else 1))
  have h1 : ∀ m : Fin W → Fin 128 → ℤ,
      ∏ i, ((if i = r then g (m i) else 1) * (if i = r' then h (m i) else 1))
        = g (m r) * h (m r') := fun m => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ r fun i => g (m i),
      Finset.prod_ite_eq' univ r' fun i => h (m i)]
    simp
  simp only [h1] at hp
  rw [← hp]
  refine Finset.prod_eq_zero (mem_univ r) ?_
  simp [hr, hg]

/-- **The Markov identity** of completeness.md Section 2.3 for masks independent and uniform
on an isotropic set: `Σ_{m ∈ I^W} ‖z‖² = |I|^W · 31 · E(S)`, with `z = foldZ m c` over `P`
positions and `E(S)` the physical energy of the `W·P` cells. -/
theorem iso_normSq {I : Finset (Fin 128 → ℤ)} (hI : Isotropic I) (hne : I.Nonempty) (W P : ℕ)
    (c : ℕ → Fin 128 → ℤ) :
    ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), normSq (foldZ (P := P) m c)
      = (#I : ℤ) ^ W * (31 * ∑ p : Fin P, ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j) := by
  have hI0 : (0 : ℤ) < #I := by exact_mod_cast card_pos.2 hne
  have hp : ∀ p : Fin P, (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I),
      ∑ k, foldZ m c p k ^ 2
      = (#I : ℤ) * ((#I : ℤ) ^ W * (31 * ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j)) := by
    intro p
    have h1 : ∀ m : Fin W → Fin 128 → ℤ, ∑ k, foldZ m c p k ^ 2
        = ∑ k, ∑ r : Fin W, ∑ r' : Fin W, negMul (m r) (pack (c (r.val * P + p.val))) k
            * negMul (m r') (pack (c (r'.val * P + p.val))) k := by
      intro m
      unfold foldZ
      simp only [sq, Finset.sum_mul_sum]
    simp only [h1]
    rw [Finset.sum_comm, mul_sum]
    have h2 : ∀ k : Fin 128, (#I : ℤ) * ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I),
        ∑ r : Fin W, ∑ r' : Fin W, negMul (m r) (pack (c (r.val * P + p.val))) k
          * negMul (m r') (pack (c (r'.val * P + p.val))) k
        = ∑ r : Fin W, (#I : ℤ) ^ W * ∑ x ∈ I,
            negMul x (pack (c (r.val * P + p.val))) k
              * negMul x (pack (c (r.val * P + p.val))) k := by
      intro k
      rw [Finset.sum_comm, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm, Finset.sum_eq_single r (fun r' _ hr' =>
        pi_sum_pair_zero I (fun x => negMul x (pack (c (r.val * P + p.val))) k)
          (fun x => negMul x (pack (c (r'.val * P + p.val))) k) (Ne.symm hr')
          (iso_mean_row hI _ k)) (by simp)]
      exact pi_sum_single I
        (fun x => negMul x (pack (c (r.val * P + p.val))) k
          * negMul x (pack (c (r.val * P + p.val))) k) r
    simp only [h2]
    rw [Finset.sum_comm]
    simp only [← mul_sum]
    have h3 : ∀ r : Fin W, ∑ k, ∑ x ∈ I, negMul x (pack (c (r.val * P + p.val))) k
        * negMul x (pack (c (r.val * P + p.val))) k
        = #I * 31 * ∑ j, pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j :=
      fun r => by rw [Finset.sum_comm, iso_row hI]
    simp only [h3, ← mul_sum]
    ring
  have hp' : ∀ p : Fin P, ∑ m ∈ Fintype.piFinset (fun _ : Fin W => I), ∑ k, foldZ m c p k ^ 2
      = (#I : ℤ) ^ W * (31 * ∑ r : Fin W, ∑ j,
          pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j) :=
    fun p => mul_left_cancel₀ hI0.ne' (hp p)
  unfold normSq
  rw [Finset.sum_comm]
  simp only [hp', ← mul_sum]

/-- The physical energy of `W·P` cells, by position and row. -/
theorem energy_rows (W P : ℕ) (c : ℕ → Fin 128 → ℤ) :
    energy (W * P) c = ((∑ p : Fin P, ∑ r : Fin W, ∑ j,
      pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j : ℤ) : ℝ) := by
  unfold energy
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun n => ∑ j : Fin 128, pack (c n) j ^ 2) (W * P),
    ← (finProdFinEquiv (m := W) (n := P)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  have e : ((finProdFinEquiv (r, p) : Fin (W * P)) : ℕ) = r.val * P + p.val := by
    show p.val + P * r.val = r.val * P + p.val
    ring
  rw [e]
  exact sum_congr rfl fun j _ => sq _

/-! ### One terminal attempt and the 4,096 retries (completeness.md Lemma 7.10) -/

/-- One terminal attempt on a legal `S_T` with `E(S_T) ≤ x` is admitted with probability at
least `g (1 − 31 x / cap_T)`: Lemma 7.8 and Markov with the identity on `I`. -/
theorem admT_prob {g : ℝ} (hL : MaskLaw 5 151 g) (hg : 0 ≤ g) (F : Filter) (s : St 6)
    (hs : Legal6 s) {x : ℝ} (hE : ET s ≤ x) :
    g * (1 - 31 * x / 1135350370) ≤ uPr (At 6) (admT F s) := by
  obtain ⟨I, -, hne, hI, hlaw⟩ := hL
  have hlaw' := hlaw F (fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
  have hI0 : (0 : ℝ) < (#I : ℝ) ^ 5 := by
    have : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
    positivity
  have hmono : uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin 5 => I) ∧
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ uPr (At 6) (admT F s) :=
    uPr_mono fun a ⟨m, hm, _, hcap⟩ => admT_of_cap F s hs a m hm hcap
  have hsum := iso_normSq hI hne 5 128 (cells lay5 noBin s)
  have hEn : ET s = ((∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j : ℤ) : ℝ) :=
    energy_rows 5 128 (cells lay5 noBin s)
  set En : ℤ := ∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j with hEnd
  set Pi5 := Fintype.piFinset fun _ : Fin 5 => I with hPi5
  have hcardPi5 : (#Pi5 : ℝ) = (#I : ℝ) ^ 5 := by
    rw [hPi5, Fintype.card_piFinset]
    simp
  have hbad : (1135350370 : ℤ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℤ) ^ 5 * (31 * En) := by
    rw [← hsum]
    calc (1135350370 : ℤ) * #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
        = ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370), 1135350370 := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370),
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum fun m hm => (not_le.1 (mem_filter.1 hm).2).le
      _ ≤ ∑ m ∈ Pi5, normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            unfold normSq
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (#(Pi5.filter fun m =>
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
      + #(Pi5.filter fun m => ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      = (#I : ℝ) ^ 5 := by
    rw [← hcardPi5]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hbad' : (1135350370 : ℝ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℝ) ^ 5 * (31 * x) := by
    have h1 : ((1135350370 : ℤ) * #(Pi5.filter fun m =>
        ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
        ≤ (((#I : ℤ) ^ 5 * (31 * En) : ℤ) : ℝ) := by exact_mod_cast hbad
    push_cast at h1
    have h2 : (#I : ℝ) ^ 5 * (31 * (En : ℝ)) ≤ (#I : ℝ) ^ 5 * (31 * x) :=
      mul_le_mul_of_nonneg_left (by rw [← hEn]; linarith) hI0.le
    linarith
  have hgood : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
      ≤ #(Pi5.filter fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
    have e : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
        = (#I : ℝ) ^ 5 - (#I : ℝ) ^ 5 * (31 * x) / 1135350370 := by ring
    rw [e]
    have h3 : (#I : ℝ) ^ 5 * (31 * x) / 1135350370
        ≥ #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have h4 : (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
      ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := by
    calc (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
        = g * ((#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)) := by ring
      _ ≤ g * #(Pi5.filter fun m =>
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) :=
          mul_le_mul_of_nonneg_left hgood hg
      _ ≤ (#I : ℝ) ^ 5 * uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
            m ∈ Pi5 ∧
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
          convert hlaw'
      _ ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := mul_le_mul_of_nonneg_left hmono hI0.le
  exact le_of_mul_le_mul_left h4 hI0

/-- `K` independent uniform attempts are all rejected with probability `(1 − p)^K`. -/
theorem uPr_exhaust {α : Type} [Fintype α] [Nonempty α] (adm : α → Prop) (K : ℕ) :
    uPr (Fin K → α) (fun x => ∀ k, ¬ adm (x k)) = (1 - uPr α adm) ^ K := by
  rw [← unif_Pr adm, ← Chain.Pr_exhaust (unif α) adm K]
  symm
  refine Pr_eq_uPr_of_const _ (fun x => ?_) _
  simp only [Chain.attempts, Chain.FinProb.pi, unif, prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow]
  rw [one_div_pow]

theorem uPr_le_one {α : Type} [Fintype α] [Nonempty α] (A : α → Prop) : uPr α A ≤ 1 := by
  rw [← unif_Pr]
  exact (unif α).Pr_le_one A

/-- The constant `g_5 = (1 − 2^-79)(1 − 0.00091)^5` of completeness.md Section 2.3. -/
def g5 : ℝ := (1 - 1 / 2 ^ 79) * (1 - 91 / 100000) ^ 5

/-- **Row `T_Tex`** (completeness-v2.md Section 7.7, completeness.md Lemmas 7.8 and 7.10): for
every legal `S_T` with `E(S_T) ≤ x_T ≤ 36,098,785`, all 4,096 terminal attempts are rejected
with probability at most `(1 − g_5 (1 − 31 x_T/cap_T))^4096 ≤ 3.9·10⁻²⁶`. -/
theorem rowTex (hL : MaskLaw 5 151 g5) {xT : ℝ} (hx : xT ≤ 36098785) :
    RowTex xT (3.9 / 10 ^ 26) := by
  intro F s hs hE
  have hg : (0.9954 : ℝ) ≤ g5 := by
    unfold g5
    norm_num
  have hp := admT_prob hL (le_trans (by norm_num) hg) F s hs (hE.trans hx)
  have hp1 := uPr_le_one (admT F s)
  have hlow : (0.01428 : ℝ) ≤ uPr (At 6) (admT F s) := by
    refine le_trans ?_ hp
    have h1 : (0.9954 : ℝ) * (1 - 31 * 36098785 / 1135350370)
        ≤ g5 * (1 - 31 * 36098785 / 1135350370) :=
      mul_le_mul_of_nonneg_right hg (by norm_num)
    refine le_trans ?_ h1
    norm_num
  rw [uPr_exhaust]
  refine (pow_le_pow_left₀ (by linarith) (by linarith : 1 - uPr (At 6) (admT F s) ≤ 1 - 0.01428)
    4096).trans ?_
  have h1 : ((1 : ℝ) - 0.01428) ^ 16 ≤ 0.7945 := by norm_num
  have h2 : (0.7945 : ℝ) ^ 16 ≤ 0.02521 := by norm_num
  have h3 : (0.02521 : ℝ) ^ 16 ≤ 3.9 / 10 ^ 26 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 0.01428) ^ 16 := pow_nonneg (by norm_num) 16
  calc ((1 : ℝ) - 0.01428) ^ 4096 = ((((1 : ℝ) - 0.01428) ^ 16) ^ 16) ^ 16 := by
        rw [← pow_mul, ← pow_mul]
    _ ≤ ((0.7945 : ℝ) ^ 16) ^ 16 :=
        pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
    _ ≤ (0.02521 : ℝ) ^ 16 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
    _ ≤ 3.9 / 10 ^ 26 := h3

end C1

end AkitaOffset

/-! ## The rows `T_Tin` and `T_5in` (energy) -/

namespace AkitaOffset

namespace C1

open OffsetDigit Chain

/-- One attempt read as (pool, (field cells, response offset)). -/
def attemptEquiv (Φ Pool O : Type) : Φ × (Pool × O) ≃ Pool × (Φ × O) where
  toFun v := (v.2.1, (v.1, v.2.2))
  invFun u := (u.2.1, (u.1, u.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- One L5 attempt: the pool gives masks whose response passes the cap, and the next stage
input has `E(S_T) > 36,098,785`. The range test is dropped (completeness.md Lemma 6.4). -/
theorem attemptT (hF : FieldLaw64) (F : Filter) (s : St 5) :
    uPr (Ph 5 × At 5) (fun v => ∃ m, poolMasks F 7 v.2.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
      36098785 < ET (mkWit (fun p k => z5 s m p k + (((v.2.2 p k).val : ℤ) - 32)) v.1))
      ≤ 2.189 / 10 ^ 21 := by
  refine uPr_comp_le (bal_equiv (attemptEquiv (Offs 56 0 × Offs 7 0) (Fin 165 → Fin (2 ^ 130))
    (Fin 128 → Fin 128 → Fin 64)))
    (A := fun u => ∃ m, poolMasks F 7 u.1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
      36098785 < ET (mkWit (fun p k => z5 s m p k + (((u.2.2 p k).val : ℤ) - 32)) u.2.1))
    (fun _ h => h) ?_
  refine uPr_prod_le fun pool => ?_
  cases hpm : poolMasks F 7 pool with
  | none =>
    refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (by norm_num))
    rintro b ⟨m, hm, -⟩
    exact absurd (hpm.symm.trans hm) (by simp)
  | some m =>
    by_cases hC : normSq (z5 s m) ≤ 1603011704
    · refine (uPr_mono ?_).trans (entryT hF (z5 s m) hC)
      rintro b ⟨m', hm', -, h⟩
      obtain rfl : m = m' := Option.some.inj (hpm.symm.trans hm')
      exact h
    · refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (by norm_num))
      rintro b ⟨m', hm', hC', -⟩
      obtain rfl : m = m' := Option.some.inj (hpm.symm.trans hm')
      exact hC hC'

/-- **Row `T_Tin`** (completeness-v2.md Section 7.6, completeness.md Lemma 7.9), with a union
bound over the 4,096 attempts in place of the ratio form of Lemma 5.3′: the bound is
`4096 · 2.189·10⁻²¹ ≤ 9·10⁻¹⁸` and holds for every `S_5`, so it uses neither `E*_5` nor
`θ_5`. -/
theorem rowTin (hF : FieldLaw64) (e5 θ5 : ℝ) {xT : ℝ} (hx : 36098785 ≤ xT) :
    RowTin e5 θ5 xT (9 / 10 ^ 18) := by
  intro F s _ _
  have h1 := attemptT hF F s
  have h2 : ∀ k : Fin 4096, uPr (Ph 5 × (Fin 4096 → At 5))
      (fun w => ∃ m, poolMasks F 7 (w.2 k).1 = some m ∧ normSq (z5 s m) ≤ 1603011704 ∧
        36098785 < ET (mkWit (fun p j => z5 s m p j + ((((w.2 k).2 p j).val : ℤ) - 32)) w.1))
      ≤ 2.189 / 10 ^ 21 := fun k =>
    uPr_comp_le (Bal.prodMap (bal_id (α := Ph 5)) (bal_eval (W := fun _ : Fin 4096 => At 5) k))
      (fun _ h => h) h1
  refine (uPr_mono (B := fun w => ∃ k : Fin 4096, ∃ m, poolMasks F 7 (w.2 k).1 = some m ∧
    normSq (z5 s m) ≤ 1603011704 ∧
    36098785 < ET (mkWit (fun p j => z5 s m p j + ((((w.2 k).2 p j).val : ℤ) - 32)) w.1)) ?_).trans
    ((uPr_exists_le _).trans ?_)
  · rintro w ⟨s6, hs, hE⟩
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ hs
    obtain ⟨m, hm, hC, rfl⟩ := bind_ite_some hk
    exact ⟨k, m, hm, hC.1, hx.trans_lt hE⟩
  · refine (sum_le_sum fun k _ => h2 k).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- Row `T_Tin` at the table value `10⁻¹²` and the threshold `x_T = 36,098,785`. -/
theorem rowTin_table (hF : FieldLaw64) (e5 θ5 : ℝ) :
    RowTin e5 θ5 36098785 0.000000000001 := fun F s h1 h2 =>
  (rowTin hF e5 θ5 le_rfl F s h1 h2).trans (by norm_num)

/-- Row `T_Tex` at the table value `10⁻¹²` and the threshold `x_T = 36,098,785`. -/
theorem rowTex_table (hL : MaskLaw 5 151 g5) : RowTex 36098785 0.000000000001 := fun F s h1 h2 =>
  (rowTex hL le_rfl F s h1 h2).trans (by norm_num)

end C1

end AkitaOffset

/-! ## The row `T_5in`, energy, in the ratio form of Lemma 5.3′ -/

namespace AkitaOffset

namespace C1

open Chain

section Ratio

variable {α β : Type} [Fintype α] [Fintype β]

theorem unif_E_prod [Nonempty α] [Nonempty β] (X : α × β → ℝ) :
    (unif (α × β)).E X = (unif α).E fun a => (unif β).E fun b => X (a, b) := by
  rw [← Chain.FinProb.E_prod (unif α) (fun _ => unif β) X]
  unfold Chain.FinProb.E
  refine sum_congr rfl fun p _ => ?_
  simp only [Chain.FinProb.prod, unif, Fintype.card_prod, Nat.cast_mul]
  rw [one_div_mul_one_div]

theorem uPr_pos_of [Nonempty α] {A : α → Prop} {a : α} (h : A a) : 0 < uPr α A := by
  rw [uPr_def]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos)
  exact_mod_cast card_pos.2 ⟨a, by simp [h]⟩

/-- On attempts `x`, if the first admitted attempt gives `s` with `B s`, the selector of
`Chain.sel` reads `1`. -/
theorem sel_firstSome {W σ : Type} (adm : W → Prop) (t : W → Option σ) (B : σ → Prop)
    (h1 : ∀ a s, t a = some s → adm a) (h2 : ∀ a, t a = none → ¬ adm a) :
    ∀ (K : ℕ) (x : Fin K → W) (s : σ), firstSome K (fun k => t (x k)) = some s → B s →
      Chain.sel adm (fun a => if ∃ s, t a = some s ∧ B s then (1 : ℝ) else 0) K x = 1
  | 0, _, _, h, _ => by simp [firstSome] at h
  | K + 1, x, s, h, hB => by
    unfold firstSome at h
    beta_reduce at h
    cases ht : t (x 0) with
    | some s' =>
      rw [ht] at h
      have hs : s' = s := Option.some.inj h
      have hex : ∃ s, t (x 0) = some s ∧ B s := ⟨s, hs ▸ ht, hB⟩
      simp only [Chain.sel, h1 _ _ ht, hex, ↓reduceIte]
    | none =>
      rw [ht] at h
      simp only [Chain.sel, h2 _ ht, ↓reduceIte]
      exact sel_firstSome adm t B h1 h2 K (Fin.tail x) s h hB

/-- A pool event `A0` and, for every pool in `A0`, a bound `c` on the probability of `Bad` over
the rest: `Pr[A0 and Bad] ≤ Pr[A0] · c`. -/
theorem uPr_cond_le {P O Φ : Type} [Fintype P] [Fintype O] [Fintype Φ] [Nonempty P] [Nonempty O]
    [Nonempty Φ] (A0 : P → Prop) (Bad : P → O × Φ → Prop) {c : ℝ}
    (h : ∀ p, A0 p → uPr (O × Φ) (Bad p) ≤ c) :
    uPr ((P × O) × Φ) (fun w => A0 w.1.1 ∧ Bad w.1.1 (w.1.2, w.2))
      ≤ uPr (P × O) (fun a => A0 a.1) * c := by
  have h0 : uPr ((P × O) × Φ) (fun w => A0 w.1.1 ∧ Bad w.1.1 (w.1.2, w.2))
      ≤ uPr (P × (O × Φ)) (fun u => A0 u.1 ∧ Bad u.1 u.2) :=
    uPr_comp_le (bal_equiv (Equiv.prodAssoc P O Φ))
      (A := fun u : P × (O × Φ) => A0 u.1 ∧ Bad u.1 u.2) (fun _ hw => hw) le_rfl
  refine h0.trans ?_
  rw [← unif_Pr, ← unif_Pr]
  unfold Chain.FinProb.Pr
  rw [← Chain.FinProb.E_mul_const, unif_E_prod, unif_E_prod]
  refine Chain.FinProb.E_mono _ fun p => ?_
  by_cases hA : A0 p
  · simp only [hA, true_and, ↓reduceIte, one_mul]
    rw [Chain.FinProb.E_const]
    have h1 := h p hA
    rw [← unif_Pr] at h1
    exact h1
  · simp only [hA, false_and, ↓reduceIte, zero_mul]
    rw [Chain.FinProb.E_const, Chain.FinProb.E_const]

/-- Lemma 5.3′ in ratio form on uniform attempts: `t φ a` is the next stage input of attempt `a`
on field cells `φ`, `adm` its admission, and `A' ⊇ adm`. If `Pr_1[A' and B] ≤ Pr_1[A'] · c`
and `Pr_1[A'] ≤ r · Pr_1[adm]`, the first admitted of `K` attempts has `B` with probability at
most `r · c`. -/
theorem uPr_firstSome_ratio {W Φ σ : Type} [Fintype W] [Fintype Φ] [Nonempty W] [Nonempty Φ]
    (adm A' : W → Prop) (t : Φ → W → Option σ) (B : σ → Prop)
    (h1 : ∀ φ a s, t φ a = some s → adm a) (h2 : ∀ φ a, t φ a = none → ¬ adm a)
    (hsub : ∀ a, adm a → A' a) (K : ℕ) {r c : ℝ} (hr0 : 0 ≤ r) (hc : 0 ≤ c)
    (hcond : uPr (W × Φ) (fun p => A' p.1 ∧ ∃ s, t p.2 p.1 = some s ∧ B s) ≤ uPr W A' * c)
    (hr : uPr W A' ≤ r * uPr W adm) :
    uPr (Φ × (Fin K → W)) (fun w => ∃ s, firstSome K (fun k => t w.1 (w.2 k)) = some s ∧ B s)
      ≤ r * c := by
  by_cases hex : ∃ a, adm a
  swap
  · refine (uPr_mono (B := fun _ => False) ?_).trans (uPr_false.le.trans (mul_nonneg hr0 hc))
    rintro w ⟨s, h, -⟩
    obtain ⟨k, hk⟩ := firstSome_some _ _ _ h
    exact hex ⟨_, h1 _ _ _ hk⟩
  obtain ⟨a0, ha0⟩ := hex
  have hp : 0 < (unif W).Pr adm := by
    rw [unif_Pr]
    exact uPr_pos_of ha0
  let f : W → Φ → ℝ := fun a φ => if ∃ s, t φ a = some s ∧ B s then 1 else 0
  have hf : ∀ a φ, 0 ≤ f a φ := fun a φ => by
    change (0 : ℝ) ≤ if _ then 1 else 0
    split_ifs <;> norm_num
  have hr' : (unif W).Pr A' ≤ r * (unif W).Pr adm := by
    rw [unif_Pr, unif_Pr]
    exact hr
  have hcond' : (unif W).E (fun a => if A' a then (unif Φ).E (f a) else 0)
      ≤ (unif W).Pr A' * c := by
    rw [unif_Pr]
    refine le_trans (le_of_eq ?_) hcond
    rw [← unif_Pr]
    unfold Chain.FinProb.Pr
    rw [unif_E_prod]
    refine congrArg _ (funext fun a => ?_)
    by_cases hA : A' a
    · simp only [hA, true_and, ↓reduceIte]
      rfl
    · simp only [hA, false_and, ↓reduceIte]
      exact ((unif Φ).E_const 0).symm
  have hmain := Chain.first_admitted_ratio_bound (unif Φ) (unif W) adm A' f K hp hsub hf hc
    hcond' hr'
  refine le_trans ?_ hmain
  rw [← chainSpace_unif_Pr K]
  unfold Chain.FinProb.Pr
  refine Chain.FinProb.E_mono _ fun w => ?_
  split_ifs with h
  · obtain ⟨s, h5, hB⟩ := h
    exact (sel_firstSome adm (t w.1) B (h1 w.1) (h2 w.1) K w.2 s h5 hB).ge
  · exact Chain.sel_nonneg _ _ (fun a => hf a w.1) K w.2

end Ratio

/-- **Hypothesis (completeness-v2.md Section 7.3; slices 3 and 9).** At L4, for every legal
`S_4` with `E(S_4) ≤ E*_4`, one attempt passes the pool and the cap with probability at most
`r4` times the probability that it is admitted: `Pr_1[A'_4] ≤ r̄_4 · p_4`. -/
def L4Ratio (e4 r4 : ℝ) : Prop :=
  ∀ (F : Filter) (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
      ≤ r4 * uPr (At 4) (adm4 F bl s)

theorem try4_some_adm (F : Filter) (bl : BinLay) (s : St 4) (c : Ph 4) (a : At 4) (s5 : St 5)
    (h : try4 F bl s c a = some s5) : adm4 F bl s a := by
  obtain ⟨m, hm, hC, -⟩ := bind_ite_some h
  exact ⟨m, hm, hC.1, hC.2⟩

theorem try4_none_adm (F : Filter) (bl : BinLay) (s : St 4) (c : Ph 4) (a : At 4)
    (h : try4 F bl s c a = none) : ¬ adm4 F bl s a := by
  rintro ⟨m, hm, hC1, hC2⟩
  unfold try4 at h
  rw [hm] at h
  have h' : (if normSq (z4 bl s m) ≤ 776026197 ∧
      InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) then
      some (mkWit (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)) c) else none) = none := h
  exact ite_none h' ⟨hC1, hC2⟩

/-- **Row `T_5in`, energy** (completeness-v2.md Section 7.4 with Lemma 5.3′, ratio form): for
`e5 ≥ μ_5 + 572,607`, the row holds with `r̄_4` times the Bernstein tail of `entry5`. -/
theorem row5inE (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4Ratio e4 r4) (hr0 : 0 ≤ r4) {e5 : ℝ}
    (he5 : mu5 + 572607 ≤ e5) :
    Row5inE e4 e5
      (r4 * Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3)))) := by
  intro F bl s hs hE
  refine uPr_firstSome_ratio (adm4 F bl s)
    (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun φ a => try4 F bl s φ a) (fun s5 => e5 < E5 s5)
    (fun φ a s5 => try4_some_adm F bl s φ a s5) (fun φ a => try4_none_adm F bl s φ a)
    (fun a ⟨m, hm, hC, _⟩ => ⟨m, hm, hC⟩) 4096 hr0 (Real.exp_pos _).le ?_ (hR F bl s hs hE)
  refine uPr_cond_le (P := Fin 172 → Fin (2 ^ 130)) (O := Fin 256 → Fin 128 → Fin 64)
    (Φ := Ph 4)
    (fun pool => ∃ m, poolMasks F 8 pool = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun pool u => ∃ s5, try4 F bl s u.2 (pool, u.1) = some s5 ∧ e5 < E5 s5) ?_
  rintro pool ⟨m, hm, hC⟩
  refine uPr_comp_le (bal_equiv (Equiv.prodComm (Fin 256 → Fin 128 → Fin 64) (Ph 4)))
    (A := fun u : Ph 4 × (Fin 256 → Fin 128 → Fin 64) =>
      e5 < E5 (mkWit (fun p k => z4 bl s m p k + (((u.2 p k).val : ℤ) - 32)) u.1))
    ?_ (entry5 hF (z4 bl s m) hC he5)
  rintro p ⟨s5, h, hE5⟩
  obtain ⟨m', hm', -, rfl⟩ := bind_ite_some h
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  exact hE5

/-- The same with the tail in decimals: `exp(−δ²/(2(V_5 + M_5 δ/3))) ≤ 0.001049355`. -/
theorem row5inE_dec (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4Ratio e4 r4) (hr0 : 0 ≤ r4) {e5 : ℝ}
    (he5 : mu5 + 572607 ≤ e5) : Row5inE e4 e5 (r4 * 0.001049355) := fun F bl s h1 h2 =>
  (row5inE hF hR hr0 he5 F bl s h1 h2).trans
    (mul_le_mul_of_nonneg_left Bernstein.tail_5_le hr0)

end C1

end AkitaOffset

end


/-! # Restated: `annulus/part0_pool.lean` -/

open Finset
open scoped Classical

noncomputable section

namespace AkitaAnnulus

/-- The probability of `A` under the uniform law on a finite nonempty type. -/
def uniformPr (Ω : Type*) [Fintype Ω] (A : Ω → Prop) [DecidablePred A] : ℝ :=
  (#(univ.filter A) : ℝ) / Fintype.card Ω

/-- `uniformPr` with the classical decidability instance. Every statement below uses `uPr`, so
that no statement depends on a choice of instance. -/
def uPr (α : Type) [Fintype α] (A : α → Prop) : ℝ := uniformPr α A

/-- The number of elements with `P`, with the classical decidability instance. -/
def cardP {α : Type} [Fintype α] (P : α → Prop) : ℕ := #(univ.filter P)

theorem cardP_eq {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    cardP P = #(univ.filter P) := by
  unfold cardP
  congr

theorem uPr_eq (α : Type) [Fintype α] (A : α → Prop) :
    uPr α A = (cardP A : ℝ) / Fintype.card α := rfl

theorem cardP_mono {α : Type} [Fintype α] {P P' : α → Prop} (h : ∀ x, P x → P' x) :
    cardP P ≤ cardP P' :=
  card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact h x hx

theorem cardP_congr {α : Type} [Fintype α] {P P' : α → Prop} (h : ∀ x, P x ↔ P' x) :
    cardP P = cardP P' :=
  congrArg cardP (funext fun x => propext (h x))

theorem cardP_eq_zero {α : Type} [Fintype α] {P : α → Prop} (h : ∀ x, ¬ P x) : cardP P = 0 := by
  rw [cardP, card_eq_zero, filter_eq_empty_iff]
  exact fun x _ => h x

theorem cardP_le_card {α : Type} [Fintype α] (P : α → Prop) : cardP P ≤ Fintype.card α :=
  card_le_univ _

theorem cardP_not {α : Type} [Fintype α] (P : α → Prop) :
    cardP (fun x => ¬ P x) + cardP P = Fintype.card α := by
  rw [cardP_eq, cardP_eq, add_comm, card_filter_add_card_filter_not, card_univ]

theorem cardP_subtype {α : Type} [Fintype α] (P : α → Prop) :
    Fintype.card {x // P x} = cardP P := by
  rw [cardP_eq, Fintype.card_subtype]

theorem uPr_congr {α : Type} [Fintype α] {A B : α → Prop} (h : ∀ x, A x ↔ B x) :
    uPr α A = uPr α B := by
  rw [uPr_eq, uPr_eq, cardP_congr h]

theorem uPr_nonneg (α : Type) [Fintype α] (A : α → Prop) : 0 ≤ uPr α A := by
  rw [uPr_eq]; positivity

theorem uPr_le_one (α : Type) [Fintype α] (A : α → Prop) : uPr α A ≤ 1 := by
  rw [uPr_eq]
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast cardP_le_card A

theorem uPr_not (α : Type) [Fintype α] [Nonempty α] (A : α → Prop) :
    uPr α (fun x => ¬ A x) = 1 - uPr α A := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [uPr_eq, uPr_eq, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hc.ne']
  exact_mod_cast cardP_not A

/-! ## 1. The first `W` entries of a list -/

section First

variable {Ω : Type*}

/-- The first `W` entries of `L`, in order; `none` when `L` is shorter than `W`. With `L` the
accepted candidates of a pool this is the selection rule of L11. -/
def firstW (W : ℕ) (L : List Ω) : Option (Fin W → Ω) :=
  if h : W ≤ L.length then some fun r => L[r.val]'(lt_of_lt_of_le r.2 h) else none

theorem firstW_eq_some_iff {W : ℕ} {L : List Ω} {m : Fin W → Ω} :
    firstW W L = some m ↔ List.ofFn m <+: L := by
  constructor
  · intro h
    unfold firstW at h
    split at h
    · rename_i hW
      have hm : (fun r : Fin W => L[r.val]'(lt_of_lt_of_le r.2 hW)) = m := Option.some.inj h
      have ht : List.ofFn m = L.take W := by
        subst hm
        apply List.ext_getElem
        · simp [hW]
        · intro i h1 h2
          simp
      rw [ht]
      exact List.take_prefix _ _
    · exact absurd h (by simp)
  · intro h
    have hlen : W ≤ L.length := by simpa using h.length_le
    unfold firstW
    split
    · congr 1
      funext r
      have h1 := h.getElem (i := r.val) (by simp)
      simpa using h1.symm
    · exact absurd hlen ‹_›

theorem firstW_isSome_iff {W : ℕ} {L : List Ω} : (firstW W L).isSome ↔ W ≤ L.length := by
  unfold firstW
  split <;> simp_all

end First

/-! ## 2. The fibre count: every selection has the same number of pools -/

section Count

variable {Ω : Type} [Fintype Ω]

/-- The number of pools of length `n` whose first `W` accepted entries are a given tuple, when
`N` candidates exist and `a` of them are accepted. -/
def cnt (N a : ℕ) : ℕ → ℕ → ℕ
  | n, 0 => N ^ n
  | 0, _ + 1 => 0
  | n + 1, W + 1 => (N - a) * cnt N a n (W + 1) + cnt N a n W

theorem cnt_zero (N a n : ℕ) : cnt N a n 0 = N ^ n := by
  cases n <;> simp [cnt]

/-- Splitting a pool into its first entry and the rest. -/
theorem card_split {n : ℕ} (R : Ω → (Fin n → Ω) → Prop) :
    cardP (fun f : Fin (n + 1) → Ω => R (f 0) fun i => f i.succ)
      = ∑ x : Ω, cardP (fun g : Fin n → Ω => R x g) := by
  have h1 : cardP (fun f : Fin (n + 1) → Ω => R (f 0) fun i => f i.succ)
      = cardP (fun p : Ω × (Fin n → Ω) => R p.1 p.2) := by
    unfold cardP
    refine card_bij' (fun f _ => (f 0, fun i => f i.succ)) (fun p _ => Fin.cons p.1 p.2)
      ?_ ?_ ?_ ?_
    · intro f hf
      simpa using hf
    · intro p hp
      simpa using hp
    · intro f _
      exact Fin.cons_self_tail f
    · intro p _
      simp
  rw [h1]
  unfold cardP
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [card_filter]

variable (q : Ω → Bool)

theorem card_prefix (t : List Ω) (ht : ∀ x ∈ t, q x = true) (n : ℕ) :
    cardP (fun pool : Fin n → Ω => t <+: (List.ofFn pool).filter q)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n t.length := by
  induction n generalizing t with
  | zero =>
    cases t with
    | nil => simp [cardP, cnt]
    | cons y t => simp [cardP, cnt]
  | succ n ih =>
    cases t with
    | nil => simp [cardP, cnt_zero]
    | cons y t =>
      have hy : q y = true := ht y (by simp)
      have ht' : ∀ x ∈ t, q x = true := fun x hx => ht x (by simp [hx])
      have hrw : cardP (fun pool : Fin (n + 1) → Ω => (y :: t) <+: (List.ofFn pool).filter q)
          = cardP (fun f : Fin (n + 1) → Ω =>
            (y :: t) <+: (f 0 :: List.ofFn fun i => f i.succ).filter q) :=
        cardP_congr fun f => by rw [List.ofFn_succ]
      rw [hrw, card_split (n := n)
        (fun (x : Ω) (g : Fin n → Ω) => (y :: t) <+: (x :: List.ofFn g).filter q),
        ← sum_filter_add_sum_filter_not univ (fun x => q x = true)]
      have hpos : ∑ x ∈ univ.filter (fun x => q x = true),
          cardP (fun g : Fin n → Ω => (y :: t) <+: (x :: List.ofFn g).filter q)
          = cnt (Fintype.card Ω) (cardP fun x => q x = true) n t.length := by
        rw [sum_eq_single_of_mem y (by simp [hy])]
        · rw [← ih t ht']
          refine cardP_congr fun g => ?_
          rw [List.filter_cons_of_pos hy, List.cons_prefix_cons]
          simp
        · intro x hx hxy
          have hqx : q x = true := (mem_filter.mp hx).2
          refine cardP_eq_zero fun g => ?_
          rw [List.filter_cons_of_pos hqx, List.cons_prefix_cons]
          exact fun h => hxy h.1.symm
      have hneg : ∑ x ∈ univ.filter (fun x => ¬ q x = true),
          cardP (fun g : Fin n → Ω => (y :: t) <+: (x :: List.ofFn g).filter q)
          = (Fintype.card Ω - cardP fun x => q x = true)
            * cnt (Fintype.card Ω) (cardP fun x => q x = true) n (t.length + 1) := by
        have hc : ∀ x ∈ univ.filter (fun x => ¬ q x = true),
            cardP (fun g : Fin n → Ω => (y :: t) <+: (x :: List.ofFn g).filter q)
            = cnt (Fintype.card Ω) (cardP fun x => q x = true) n (t.length + 1) := by
          intro x hx
          have hqx : ¬ q x = true := (mem_filter.mp hx).2
          rw [← List.length_cons (a := y), ← ih (y :: t) ht]
          refine cardP_congr fun g => ?_
          rw [List.filter_cons_of_neg hqx]
        have hn : #(univ.filter fun x => ¬ q x = true)
            = Fintype.card Ω - cardP fun x => q x = true := by
          have h := cardP_not fun x => q x = true
          rw [cardP_eq fun x => ¬ q x = true] at h
          omega
        rw [sum_congr rfl hc, sum_const, smul_eq_mul, hn]
      rw [hpos, hneg, List.length_cons, cnt, add_comm]

omit [Fintype Ω] in
theorem firstW_mem {W : ℕ} {l : List Ω} {m : Fin W → Ω} (h : firstW W (l.filter q) = some m)
    (r : Fin W) : q (m r) = true := by
  have hmem : m r ∈ l.filter q := (firstW_eq_some_iff.mp h).subset (by simp)
  exact (List.mem_filter.mp hmem).2

/-- **Fibre form of the product law.** The pools whose first `W` accepted entries satisfy `Q`
number `cnt · #{m accepted entrywise with Q m}`: every accepted tuple has the same number of
pools above it. -/
theorem card_event (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    cardP (fun pool : Fin n → Ω => ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ Q m)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * cardP (fun m : Fin W → Ω => (∀ r, q (m r) = true) ∧ Q m) := by
  have hU : (univ.filter fun pool : Fin n → Ω =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ Q m)
      = (univ.filter fun m : Fin W → Ω => (∀ r, q (m r) = true) ∧ Q m).biUnion
        fun m => univ.filter fun pool : Fin n → Ω =>
          List.ofFn m <+: (List.ofFn pool).filter q := by
    ext pool
    simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    constructor
    · rintro ⟨m, hm, hQ⟩
      exact ⟨m, ⟨firstW_mem q hm, hQ⟩, firstW_eq_some_iff.mp hm⟩
    · rintro ⟨m, ⟨_, hQ⟩, hp⟩
      exact ⟨m, firstW_eq_some_iff.mpr hp, hQ⟩
  rw [cardP_eq, hU, card_biUnion]
  · have hc : ∀ m ∈ univ.filter fun m : Fin W → Ω => (∀ r, q (m r) = true) ∧ Q m,
        #(univ.filter fun pool : Fin n → Ω => List.ofFn m <+: (List.ofFn pool).filter q)
        = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W := by
      intro m hm
      have hq : ∀ x ∈ List.ofFn m, q x = true := by
        intro x hx
        obtain ⟨r, rfl⟩ := (List.mem_ofFn' _ _).mp hx
        exact (mem_filter.mp hm).2.1 r
      rw [← cardP_eq, card_prefix q (List.ofFn m) hq n, List.length_ofFn]
    rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm, ← cardP_eq]
  · intro m _ m' _ hne
    rw [Function.onFun, disjoint_left]
    intro pool h1 h2
    have e1 := firstW_eq_some_iff.mpr (mem_filter.mp h1).2
    have e2 := firstW_eq_some_iff.mpr (mem_filter.mp h2).2
    exact hne (Option.some.inj (e1.symm.trans e2))

theorem card_all (p : Ω → Prop) (W : ℕ) :
    cardP (fun m : Fin W → Ω => ∀ r, p (m r)) = cardP p ^ W := by
  have h : (univ.filter fun m : Fin W → Ω => ∀ r, p (m r))
      = Fintype.piFinset fun _ : Fin W => univ.filter p := by
    ext m
    simp [Fintype.mem_piFinset]
  rw [cardP_eq, h, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← cardP_eq]

theorem card_success (n W : ℕ) :
    cardP (fun pool : Fin n → Ω => (firstW W ((List.ofFn pool).filter q)).isSome)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * (cardP fun x => q x = true) ^ W := by
  have h := card_event q n W fun _ => True
  rw [cardP_congr (P' := fun m : Fin W → Ω => ∀ r, q (m r) = true) (fun m => by simp),
    card_all (fun x => q x = true) W] at h
  rw [← h]
  refine cardP_congr fun pool => ?_
  rw [Option.isSome_iff_exists]
  simp

omit [Fintype Ω] in
/-- The pool succeeds iff at least `W` of its entries are accepted. The failure event is
`AkitaFilter.poolFail`. -/
theorem success_iff (n W : ℕ) (pool : Fin n → Ω) :
    (firstW W ((List.ofFn pool).filter q)).isSome
      ↔ W ≤ #(univ.filter fun i => q (pool i) = true) := by
  rw [firstW_isSome_iff, ← List.countP_eq_length_filter, List.countP_ofFn]

end Count

/-! ## 3. The product law: given success, the selected entries are independent and uniform -/

section Law

variable {Ω : Type} [Fintype Ω] (q : Ω → Bool) (i : Ω → Prop)

/-- Tuples in the inner set are functions into the subtype. -/
theorem card_inner_tuples (W : ℕ) (Q : (Fin W → Ω) → Prop) :
    cardP (fun m : Fin W → Ω => (∀ r, i (m r)) ∧ Q m)
      = cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) := by
  rw [cardP_eq, cardP_eq]
  refine card_bij' (fun m h r => ⟨m r, (mem_filter.mp h).2.1 r⟩) (fun m _ r => (m r).1)
    ?_ ?_ ?_ ?_
  · intro m h
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2.2⟩
  · intro m h
    exact mem_filter.mpr ⟨mem_univ _, fun r => (m r).2, (mem_filter.mp h).2⟩
  · intro m _
    rfl
  · intro m _
    rfl

variable (hi : ∀ x, i x → q x = true)
include hi

theorem card_inner_event (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    cardP (fun pool : Fin n → Ω =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      = cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) := by
  rw [card_event q n W fun m => (∀ r, i (m r)) ∧ Q m, ← card_inner_tuples]
  congr 1
  exact cardP_congr fun m => ⟨fun h => h.2, fun h => ⟨fun r => hi _ (h.1 r), h⟩⟩

/-- **The product law, exact form.** With `a` accepted candidates of which `b` are inner:
`Pr[pool succeeds, all selected inner, Q] · a^W = Pr[pool succeeds] · b^W · Pr_{I^W}[Q]`, where
`Pr_{I^W}` is the law of `W` independent uniform inner candidates. -/
theorem pool_inner_exact (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      * (cardP fun x => q x = true : ℝ) ^ W
      = uPr (Fin n → Ω) (fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
        * (cardP i : ℝ) ^ W * uPr (Fin W → {x // i x}) (fun m => Q fun r => (m r).1) := by
  have hK : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) ≤ cardP i ^ W := by
    rw [← card_inner_tuples, ← card_all]
    exact cardP_mono fun m h => h.1
  have hcard : Fintype.card (Fin W → {x // i x}) = cardP i ^ W := by
    rw [Fintype.card_fun, cardP_subtype, Fintype.card_fin]
  rw [uPr_eq, uPr_eq, uPr_eq, card_inner_event q i hi, card_success, hcard]
  push_cast
  rcases Nat.eq_zero_or_pos (cardP i ^ W) with h0 | hpos
  · have hK0 : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) = 0 := by omega
    rw [hK0]
    simp
  · have hb : ((cardP i : ℝ)) ^ W ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp

/-- **The product law, count form.** `Pr[pool succeeds, all selected inner, Q] · a^W =
Pr[pool succeeds] · #{inner tuples with Q}`. -/
theorem pool_inner_count (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      * (cardP fun x => q x = true : ℝ) ^ W
      = uPr (Fin n → Ω) (fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
        * cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) := by
  rw [uPr_eq, uPr_eq, card_inner_event q i hi, card_success]
  push_cast
  ring

/-- **The product law, row form.** On the event "the pool succeeds and all `W` selected
candidates are inner", an event of the selection has at most its probability under `W`
independent uniform inner candidates. -/
theorem pool_inner_le (n W : ℕ) (Q : (Fin W → Ω) → Prop) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ (∀ r, i (m r)) ∧ Q m)
      ≤ uPr (Fin W → {x // i x}) (fun m => Q fun r => (m r).1) := by
  have hcard : Fintype.card (Fin W → {x // i x}) = cardP i ^ W := by
    rw [Fintype.card_fun, cardP_subtype, Fintype.card_fin]
  have hba : cardP i ≤ cardP fun x => q x = true := cardP_mono hi
  have hS : cnt (Fintype.card Ω) (cardP fun x => q x = true) n W * cardP i ^ W
      ≤ Fintype.card (Fin n → Ω) := by
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hba W)) ?_
    rw [← card_success q n W]
    exact cardP_le_card _
  rw [uPr_eq, uPr_eq, card_inner_event q i hi, hcard]
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin n → Ω)) with hT | hT
  · rw [hT]
    simp only [Nat.cast_zero, div_zero]
    positivity
  rcases Nat.eq_zero_or_pos (cardP i ^ W) with h0 | hpos
  · rw [h0]
    simp only [Nat.cast_zero, div_zero]
    have hK : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) ≤ cardP i ^ W := by
      rw [← card_inner_tuples, ← card_all]
      exact cardP_mono fun m h => h.1
    have hK0 : cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1) = 0 := by omega
    rw [hK0]
    simp
  · rw [div_le_div_iff₀ (by exact_mod_cast hT) (by exact_mod_cast hpos)]
    have h := Nat.mul_le_mul_left
      (cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)) hS
    have h' : (cnt (Fintype.card Ω) (cardP fun x => q x = true) n W
        * cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)) * cardP i ^ W
        ≤ cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)
          * Fintype.card (Fin n → Ω) := by
      calc _ = cardP (fun m : Fin W → {x // i x} => Q fun r => (m r).1)
            * (cnt (Fintype.card Ω) (cardP fun x => q x = true) n W * cardP i ^ W) := by ring
        _ ≤ _ := h
    exact_mod_cast h'

/-- The event `G`: the pool succeeds and all selected candidates are inner. -/
theorem pool_G_eq (n W : ℕ) :
    uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ ∀ r, i (m r))
      * (cardP fun x => q x = true : ℝ) ^ W
      = uPr (Fin n → Ω) (fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
        * (cardP i : ℝ) ^ W := by
  have h1 := card_event q n W fun m => ∀ r, i (m r)
  rw [cardP_congr (P' := fun m : Fin W → Ω => ∀ r, i (m r))
    (fun m => ⟨fun h => h.2, fun h => ⟨fun r => hi _ (h r), h⟩⟩), card_all] at h1
  rw [uPr_eq, uPr_eq, h1, card_success]
  push_cast
  ring

/-- **The bound on `G^c`.** If the pool succeeds with probability at least `1 − ε` and the inner
candidates are at least a `1 − η` fraction of the accepted ones, then `Pr[G^c] ≤ 1 − (1 − ε)(1 − η)^W`.
This is `Pr[G_h^c] ≤ 1 − g_k` of `completeness.md` Section 2.3. -/
theorem pool_notG_le (n W : ℕ) {ε η : ℝ} (hη : η ≤ 1)
    (ha : 0 < cardP fun x => q x = true)
    (hs : 1 - ε ≤ uPr (Fin n → Ω) fun pool => (firstW W ((List.ofFn pool).filter q)).isSome)
    (hr : (1 - η) * (cardP fun x => q x = true : ℝ) ≤ cardP i) :
    uPr (Fin n → Ω) (fun pool =>
        ¬ ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ ∀ r, i (m r))
      ≤ 1 - (1 - ε) * (1 - η) ^ W := by
  have hne : Nonempty Ω := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : cardP (fun x : Ω => q x = true) = 0 := cardP_eq_zero fun x => (hemp.false x).elim
    omega
  have haR : (0 : ℝ) < (cardP fun x => q x = true : ℝ) := by exact_mod_cast ha
  rw [uPr_not]
  have hG := pool_G_eq q i hi n W
  have hpow : (1 - η) ^ W * (cardP fun x => q x = true : ℝ) ^ W ≤ (cardP i : ℝ) ^ W := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) haR.le) hr W
  have h1 : (1 - ε) * (1 - η) ^ W * (cardP fun x => q x = true : ℝ) ^ W
      ≤ uPr (Fin n → Ω) (fun pool =>
        ∃ m, firstW W ((List.ofFn pool).filter q) = some m ∧ ∀ r, i (m r))
        * (cardP fun x => q x = true : ℝ) ^ W := by
    rw [hG, mul_assoc]
    exact mul_le_mul hs hpow (mul_nonneg (pow_nonneg (by linarith) W) (pow_nonneg haR.le W))
      (uPr_nonneg _ _)
  have h2 := le_of_mul_le_mul_right h1 (pow_pos haR W)
  linarith

end Law

end AkitaAnnulus

end

open Finset
open scoped Classical

noncomputable section

namespace AkitaOffset

namespace C1

/-! ## Restated: `Colex.lean` lines 134 to 198, 304 to 309 and 335 to 349 -/

section Order

theorem fin_lower_iff {k : ℕ} (P : Finset (Fin k)) (hP : ∀ i ∈ P, ∀ j, j ≤ i → j ∈ P)
    (i : Fin k) : i ∈ P ↔ i.val < #P := by
  constructor
  · intro hi
    have h1 : Iic i ⊆ P := fun j hj => hP i hi j (mem_Iic.mp hj)
    have h2 := card_le_card h1
    rw [Fin.card_Iic] at h2
    omega
  · intro hi
    by_contra hni
    have h1 : P ⊆ Iio i := fun j hj => mem_Iio.mpr (lt_of_not_ge fun hij => hni (hP j hj i hij))
    have h2 := card_le_card h1
    rw [Fin.card_Iio] at h2
    omega

variable {α : Type*} [LinearOrder α]

theorem filter_lt_eq_map (s : Finset α) {k : ℕ} (h : #s = k) (t : α) :
    s.filter (· < t) =
      (univ.filter fun j : Fin k => s.orderEmbOfFin h j < t).map (s.orderEmbOfFin h).toEmbedding := by
  conv_lhs => rw [← map_orderEmbOfFin_univ s h]
  rw [filter_map]
  rfl

/-- The elements of `s` below `t` are the first `#{x ∈ s | x < t}` elements of `s`. -/
theorem orderEmb_lt_iff (s : Finset α) {k : ℕ} (h : #s = k) (t : α) (i : Fin k) :
    s.orderEmbOfFin h i < t ↔ i.val < #(s.filter (· < t)) := by
  rw [filter_lt_eq_map s h t, card_map, ← fin_lower_iff _ _ i]
  · simp
  · intro a ha j hja
    rw [mem_filter] at ha ⊢
    exact ⟨mem_univ _, lt_of_le_of_lt ((s.orderEmbOfFin h).monotone hja) ha.2⟩

theorem sum_prefix {M : Type*} [AddCommMonoid M] (s : Finset α) {k : ℕ} (h : #s = k) (t : α)
    (G : α → M) (H : ℕ → M) (hH : ∀ i : Fin k, H i.val = G (s.orderEmbOfFin h i)) :
    ∑ r ∈ range #(s.filter (· < t)), H r = ∑ x ∈ s.filter (· < t), G x := by
  have hN : #(s.filter (· < t)) ≤ k := (card_filter_le _ _).trans h.le
  have key : ∑ x ∈ s.filter (· < t), G x =
      ∑ j : Fin k, if j.val < #(s.filter (· < t)) then H j.val else 0 := by
    conv_lhs => rw [filter_lt_eq_map s h t, sum_map, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    rw [hH j]
    exact if_congr (orderEmb_lt_iff s h t j) rfl rfl
  rw [key, Fin.sum_univ_eq_sum_range (fun r => if r < #(s.filter (· < t)) then H r else 0) k,
    ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [mem_range, mem_filter]
  omega

/-- The rank of the `j`-th smallest element. -/
theorem card_filter_lt_orderEmb (s : Finset α) {k : ℕ} (h : #s = k) (j : Fin k) :
    #(s.filter (· < s.orderEmbOfFin h j)) = j.val := by
  have h1 := orderEmb_lt_iff s h (s.orderEmbOfFin h j)
  have h3 := h1 j
  simp only [lt_self_iff_false, false_iff, not_lt] at h3
  by_contra hne
  have h4 : #(s.filter (· < s.orderEmbOfFin h j)) < j.val := lt_of_le_of_ne h3 hne
  have h5 := h1 ⟨#(s.filter (· < s.orderEmbOfFin h j)), h4.trans j.2⟩
  simp only [OrderEmbedding.lt_iff_lt, lt_self_iff_false, iff_false, not_lt] at h5
  exact absurd (Fin.le_def.mp h5) (not_le.mpr h4)

end Order

section Cylinders

variable {n : ℕ}

theorem card_colexSets (n m : ℕ) : #(colexSets n m) = n.choose m := by
  simp [colexSets]

theorem colexSet_eq {m : ℕ} (i : Fin #(colexSets n m)) :
    colexSet n m i.val = ofColex ((colexSets n m).orderEmbOfFin rfl i) := by
  simp only [colexSet, i.2, ↓reduceDIte]

theorem card_colexSet {m r : ℕ} (hr : r < #(colexSets n m)) : #(colexSet n m r) = m := by
  have h := colexSet_eq (n := n) (m := m) ⟨r, hr⟩
  have h2 := (colexSets n m).orderEmbOfFin_mem rfl ⟨r, hr⟩
  obtain ⟨S, hS, hS2⟩ := mem_map.mp
    (show _ ∈ map toColex.toEmbedding (powersetCard m univ) from h2)
  rw [h]
  rw [← hS2]
  exact (mem_powersetCard.mp hS).2

theorem colexSet_injOn (n m : ℕ) :
    Set.InjOn (colexSet n m) {r | r < #(colexSets n m)} := by
  intro r hr r' hr' h
  rw [colexSet_eq ⟨r, hr⟩, colexSet_eq ⟨r', hr'⟩] at h
  have := (colexSets n m).orderEmbOfFin rfl |>.injective (ofColex.injective h)
  exact congrArg Fin.val this

end Cylinders

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

/-! ## 1. The colex layout: in-range 130-bit candidates are the masks of weight 31 -/

section MaskBij

theorem exists_colexSet {n m : ℕ} {S : Finset (Fin n)} (hS : #S = m) :
    ∃ r, r < #(colexSets n m) ∧ colexSet n m r = S := by
  have hmem : toColex S ∈ colexSets n m :=
    mem_map_of_mem _ (mem_powersetCard.mpr ⟨subset_univ _, hS⟩)
  have hr : toColex S ∈ Set.range ((colexSets n m).orderEmbOfFin rfl) := by
    rw [range_orderEmbOfFin]
    exact hmem
  obtain ⟨i, hi⟩ := hr
  refine ⟨i.val, i.2, ?_⟩
  rw [colexSet_eq i, hi]
  rfl

theorem signedMask_ne_zero_iff {n : ℕ} (S : Finset (Fin n)) (s : ℕ) (i : Fin n) :
    signedMask S s i ≠ 0 ↔ i ∈ S := by
  unfold signedMask
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte, iff_true]
    split_ifs <;> norm_num
  · simp [hi]

theorem signedMask_support {n : ℕ} (S : Finset (Fin n)) (s : ℕ) :
    (univ.filter fun i => signedMask S s i ≠ 0) = S := by
  ext i
  rw [mem_filter, signedMask_ne_zero_iff]
  simp

theorem signedMask_orderEmb {n k : ℕ} (S : Finset (Fin n)) (h : #S = k) (s : ℕ) (j : Fin k) :
    signedMask S s (S.orderEmbOfFin h j) = if s.testBit j.val then -1 else 1 := by
  unfold signedMask
  simp only [S.orderEmbOfFin_mem h j, ↓reduceIte, card_filter_lt_orderEmb S h j]

/-- The sign word is determined by the mask. -/
theorem signedMask_signs_inj {n k : ℕ} (S : Finset (Fin n)) (h : #S = k) {s s' : ℕ}
    (hs : s < 2 ^ k) (hs' : s' < 2 ^ k) (heq : signedMask S s = signedMask S s') : s = s' := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  by_cases ht : t < k
  · have h1 := congrFun heq (S.orderEmbOfFin h ⟨t, ht⟩)
    rw [signedMask_orderEmb, signedMask_orderEmb] at h1
    cases hb : s.testBit t <;> cases hb' : s'.testBit t <;> simp [hb, hb'] at h1 ⊢
  · have hk : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (not_lt.mp ht)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hs hk),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hs' hk)]

/-- Every sign pattern on the support is a sign word. -/
theorem exists_signs {n k : ℕ} (S : Finset (Fin n)) (h : #S = k) (m : Fin n → ℤ)
    (hm : ∀ i, m i = 0 ∨ m i = 1 ∨ m i = -1) (hsupp : ∀ i, m i ≠ 0 ↔ i ∈ S) :
    ∃ s, s < 2 ^ k ∧ signedMask S s = m := by
  refine ⟨Nat.ofBits fun t : Fin k => decide (m (S.orderEmbOfFin h t) = -1),
    Nat.ofBits_lt_two_pow _, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · have hr : i ∈ Set.range (S.orderEmbOfFin h) := by
      rw [range_orderEmbOfFin]
      exact hi
    obtain ⟨j, rfl⟩ := hr
    rw [signedMask_orderEmb, Nat.testBit_ofBits_lt _ _ j.2]
    have h0 := (hsupp _).mpr hi
    rcases hm (S.orderEmbOfFin h j) with h1 | h1 | h1
    · exact absurd h1 h0
    · simp [h1]
    · simp [h1]
  · have h0 : m i = 0 := by
      by_contra hne
      exact hi ((hsupp i).mp hne)
    unfold signedMask
    simp only [hi, ↓reduceIte, h0]

theorem signedMask_shell (S : Finset (Fin 128)) (hS : #S = 31) (s : ℕ) :
    Shell31 (signedMask S s) := by
  refine ⟨fun i => ?_, ?_⟩
  · unfold signedMask
    split_ifs <;> simp
  · rw [signedMask_support, hS]

theorem choose_le : Nat.choose 128 31 * 2 ^ 31 ≤ 2 ^ 130 := by decide +kernel

/-- **The colex layout.** On in-range 130-bit candidates `mask31` is a bijection onto the masks
of weight 31: the high bits are the colex rank of the support and the low 31 bits are the signs
in increasing position order. -/
structure MaskBij : Prop where
  range : ∀ c : Fin (2 ^ 130), inRange31 c.val → Shell31 (mask31 c.val)
  inj : ∀ c c' : Fin (2 ^ 130), inRange31 c.val → inRange31 c'.val →
    mask31 c.val = mask31 c'.val → c = c'
  surj : ∀ m, Shell31 m → ∃ c : Fin (2 ^ 130), inRange31 c.val ∧ mask31 c.val = m

theorem maskBij : MaskBij where
  range c hc := signedMask_shell _ (card_colexSet hc) _
  inj c c' hc hc' h := by
    unfold mask31 at h
    have hsupp := congrArg (fun m : Fin 128 → ℤ => univ.filter fun i => m i ≠ 0) h
    simp only [signedMask_support] at hsupp
    have hr : c.val / 2 ^ 31 = c'.val / 2 ^ 31 := colexSet_injOn 128 31 hc hc' hsupp
    rw [← hr] at h
    have hs := signedMask_signs_inj _ (card_colexSet hc) (Nat.mod_lt _ (by positivity))
      (Nat.mod_lt _ (by positivity)) h
    refine Fin.ext ?_
    rw [← Nat.div_add_mod c.val (2 ^ 31), ← Nat.div_add_mod c'.val (2 ^ 31), hr, hs]
  surj m hm := by
    obtain ⟨r, hr, hS⟩ := exists_colexSet (n := 128) (m := 31)
      (S := univ.filter fun i => m i ≠ 0) hm.2
    obtain ⟨s, hs, hsm⟩ := exists_signs (univ.filter fun i => m i ≠ 0) hm.2 m hm.1
      (fun i => by simp)
    have hr' : r < Nat.choose 128 31 := by rwa [card_colexSets] at hr
    have hlt : r * 2 ^ 31 + s < 2 ^ 130 := by
      have h1 : (r + 1) * 2 ^ 31 ≤ Nat.choose 128 31 * 2 ^ 31 := Nat.mul_le_mul_right _ hr'
      have h2 := choose_le
      have h3 : (r + 1) * 2 ^ 31 = r * 2 ^ 31 + 2 ^ 31 := by ring
      omega
    have hdiv : (r * 2 ^ 31 + s) / 2 ^ 31 = r := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hs,
        Nat.zero_add]
    have hmod : (r * 2 ^ 31 + s) % 2 ^ 31 = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
    refine ⟨⟨r * 2 ^ 31 + s, hlt⟩, ?_, ?_⟩
    · show (r * 2 ^ 31 + s) / 2 ^ 31 < #(colexSets 128 31)
      rw [hdiv]
      exact hr
    · show signedMask (colexSet 128 31 ((r * 2 ^ 31 + s) / 2 ^ 31)) ((r * 2 ^ 31 + s) % 2 ^ 31) = m
      rw [hdiv, hmod, hS, hsm]

end MaskBij

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

/-! ## 2. The outer set of the model is the outer level set of `Filter.lean` -/

section Translate

theorem evalOdd_eq (c : Fin 128 → ℤ) (k : Fin 128) :
    evalOdd c k = AkitaFilter.eval c (AkitaFilter.oddRoot 128 k.val) := by
  unfold evalOdd AkitaFilter.eval AkitaFilter.oddRoot
  refine sum_congr rfl fun j _ => ?_
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

theorem outer_iff (c : Fin 128 → ℤ) : Outer c ↔ AkitaFilter.Spectral (· ≤ 13) c := by
  rw [AkitaFilter.spectral_iff]
  exact forall_congr' fun k => by rw [evalOdd_eq]

theorem shell31_iff (c : Fin 128 → ℤ) : Shell31 c ↔ AkitaFilter.IsShell 31 c := by
  unfold Shell31 AkitaFilter.IsShell
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> convert h

/-- The accepted masks of the exact filter: the outer level set `O = {ρ ≤ 13}` of the shell. -/
def outerMasks : Finset (Fin 128 → ℤ) := AkitaFilter.outerSet 128

/-- **The translation.** `Filter.lean`'s `outerSet` is the model's `Shell31 ∧ Outer`. -/
theorem mem_outerMasks (c : Fin 128 → ℤ) : c ∈ outerMasks ↔ Shell31 c ∧ Outer c := by
  unfold outerMasks AkitaFilter.outerSet AkitaFilter.outer
  rw [AkitaFilter.mem_level, shell31_iff, outer_iff]

theorem outerSet_cross {d : ℕ} [NeZero d] (hd : d = 128) {i j : Fin d} (hij : i ≠ j) :
    ∑ c ∈ AkitaFilter.outerSet d, c i * c j = 0 :=
  AkitaFilter.sum_mul_eq_zero (e := 7) (by rw [hd]; norm_num)
    (AkitaFilter.level_invariant 31 (· ≤ 13)) hij

theorem outerSet_diag {d : ℕ} [NeZero d] (hd : d = 128) (i : Fin d) :
    128 * ∑ c ∈ AkitaFilter.outerSet d, c i ^ 2 = #(AkitaFilter.outerSet d) * 31 := by
  have h := AkitaFilter.card_mul_sum_sq (AkitaFilter.level_invariant (d := d) 31 (· ≤ 13))
    (w := ((31 : ℕ) : ℤ)) (fun c hc => AkitaFilter.level_energy c hc) i
  rw [show (d : ℤ) = 128 by rw [hd]; norm_num] at h
  unfold AkitaFilter.outerSet AkitaFilter.outer
  exact_mod_cast h

/-- **Isotropy of the accepted set.** The outer level set is closed under the signed coordinate
permutations (`AkitaFilter.level_invariant`), so it has mean zero and second-moment matrix
`(31/128)·Id`. -/
theorem outerMasks_isotropic : Isotropic outerMasks where
  mean i := AkitaFilter.sum_coord_eq_zero (AkitaFilter.level_invariant 31 (· ≤ 13)) i
  cross _ _ hij := outerSet_cross rfl hij
  diag i := outerSet_diag rfl i

/-- The acceptance rate of the exact filter is at least `12/25` (`AkitaFilter.alpha`, since the
inner set lies in the outer set). -/
theorem accFloor_le_outerMasks : AkitaFilter.accFloor ≤ #outerMasks :=
  AkitaFilter.accFloor_le (d := 128) rfl
    ⟨AkitaFilter.innerSet_subset_outerSet, subset_refl _⟩

theorem accFloor_pos : 0 < AkitaFilter.accFloor := by decide +kernel

theorem outerMasks_nonempty : outerMasks.Nonempty :=
  card_pos.mp (lt_of_lt_of_le accFloor_pos accFloor_le_outerMasks)

end Translate

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

/-! ## 3. The mask law of the exact filter -/

section Law

/-- The exact filter of the edited protocol: a mask is accepted iff it lies in the outer level
set `O = {ρ ≤ 13}`. -/
def outerFilter : Filter where
  acc := Outer
  inner c h k := (h k).le.trans (by norm_num)
  outer _ h := h

theorem uPr_bridge (α : Type) [Fintype α] (A : α → Prop) : AkitaAnnulus.uPr α A = uPr α A := rfl

/-- The acceptance test of a candidate, as `poolMasks` writes it. -/
def accB (F : Filter) : Fin (2 ^ 130) → Bool := fun c => inRange31 c.val ∧ F.acc (mask31 c.val)

theorem poolMasks_eq (F : Filter) {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    poolMasks F W pool
      = (AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F))).map
        fun m r => mask31 (m r).val := by
  unfold poolMasks AkitaAnnulus.firstW accB
  split <;> rfl

variable {F : Filter} {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ F.acc c)
include hI

theorem mem_of_accB {c : Fin (2 ^ 130)} (h : accB F c = true) : mask31 c.val ∈ I :=
  (hI _).mpr ⟨maskBij.range c (of_decide_eq_true h).1, (of_decide_eq_true h).2⟩

/-- The accepted candidates are in bijection with the accepted masks. -/
theorem card_accB : AkitaAnnulus.cardP (fun c => accB F c = true) = #I := by
  rw [AkitaAnnulus.cardP_eq]
  refine card_bij (fun c _ => mask31 c.val) ?_ ?_ ?_
  · intro c hc
    exact mem_of_accB hI (mem_filter.mp hc).2
  · intro c hc c' hc' h
    exact maskBij.inj c c' (of_decide_eq_true (mem_filter.mp hc).2).1
      (of_decide_eq_true (mem_filter.mp hc').2).1 h
  · intro m hm
    obtain ⟨c, hc, rfl⟩ := maskBij.surj m ((hI m).mp hm).1
    exact ⟨c, mem_filter.mpr ⟨mem_univ _, decide_eq_true ⟨hc, ((hI _).mp hm).2⟩⟩, rfl⟩

/-- Tuples of accepted candidates are in bijection with tuples of accepted masks. The predicate
`i` is the accepted predicate, kept abstract so that the statement applies to the subtype that
`AkitaAnnulus.pool_inner_count` produces. -/
theorem card_accB_tuples (i : Fin (2 ^ 130) → Prop) (hi : ∀ c, i c ↔ accB F c = true) (W : ℕ)
    (A : (Fin W → Fin 128 → ℤ) → Prop) :
    AkitaAnnulus.cardP (fun c : Fin W → {c : Fin (2 ^ 130) // i c} => A fun r => mask31 (c r).1.val)
      = #((Fintype.piFinset fun _ : Fin W => I).filter A) := by
  rw [AkitaAnnulus.cardP_eq]
  refine card_bij (fun c _ r => mask31 (c r).1.val) ?_ ?_ ?_
  · intro c hc
    exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun r => mem_of_accB hI ((hi _).mp (c r).2),
      (mem_filter.mp hc).2⟩
  · intro c _ c' _ h
    funext r
    exact Subtype.ext (maskBij.inj _ _ (of_decide_eq_true ((hi _).mp (c r).2)).1
      (of_decide_eq_true ((hi _).mp (c' r).2)).1 (congrFun h r))
  · intro m hm
    have hm1 := Fintype.mem_piFinset.mp (mem_filter.mp hm).1
    choose f hf using fun r => maskBij.surj (m r) ((hI _).mp (hm1 r)).1
    have hfm : (fun r => mask31 (f r).val) = m := funext fun r => (hf r).2
    refine ⟨fun r => ⟨f r, (hi _).mpr (decide_eq_true ⟨(hf r).1, ?_⟩)⟩,
      mem_filter.mpr ⟨mem_univ _, ?_⟩, hfm⟩
    · rw [(hf r).2]
      exact ((hI _).mp (hm1 r)).2
    · show A fun r => mask31 (f r).val
      rw [hfm]
      exact (mem_filter.mp hm).2

/-- Every mask the filter selects lies in `I`: the event "all masks in `I`" is the event "the
pool gives `W` masks". -/
theorem poolMasks_mem {n W : ℕ} {a : Fin n → Fin (2 ^ 130)} {m : Fin W → Fin 128 → ℤ}
    (h : poolMasks F W a = some m) (r : Fin W) : m r ∈ I := by
  rw [poolMasks_eq] at h
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp h
  exact mem_of_accB hI (AkitaAnnulus.firstW_mem _ hc r)

theorem poolMasks_event_iff {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130))
    (A : (Fin W → Fin 128 → ℤ) → Prop) :
    (∃ m, poolMasks F W pool = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)
      ↔ ∃ c, AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F)) = some c ∧
        (∀ r, accB F (c r) = true) ∧ A fun r => mask31 (c r).val := by
  rw [poolMasks_eq]
  constructor
  · rintro ⟨m, hm, -, hA⟩
    obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.mp hm
    exact ⟨c, hc, AkitaAnnulus.firstW_mem (accB F) hc, hA⟩
  · rintro ⟨c, hc, hacc, hA⟩
    exact ⟨_, Option.map_eq_some_iff.mpr ⟨c, hc, rfl⟩,
      Fintype.mem_piFinset.mpr fun r => mem_of_accB hI (hacc r), hA⟩

/-- **The product law of the exact filter, exact form.** For a filter whose accepted masks are
exactly the finite set `I`: `Pr[the pool gives W masks m, and A(m)] · #I^W =
Pr[the pool gives W masks] · #{m ∈ I^W | A(m)}`. Given that the pool does not run out, the `W`
masks are independent and uniform on `I`. Every selected mask lies in `I`, so the event
"all masks in `I`" is the event "the pool gives `W` masks". -/
theorem poolMasks_exact (n W : ℕ) (A : (Fin W → Fin 128 → ℤ) → Prop) :
    uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)
      * (#I : ℝ) ^ W
      = uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => I).filter A) := by
  have h := AkitaAnnulus.pool_inner_count (accB F) (fun c => accB F c = true) (fun _ h => h) n W
    fun c => A fun r => mask31 (c r).val
  rw [card_accB_tuples hI (fun c => accB F c = true) (fun _ => Iff.rfl) W A, card_accB hI,
    uPr_bridge, uPr_bridge] at h
  have e1 : uPr (Fin n → Fin (2 ^ 130))
      (fun a => ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m)
      = uPr (Fin n → Fin (2 ^ 130)) (fun pool =>
        ∃ c, AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F)) = some c ∧
          (∀ r, accB F (c r) = true) ∧ A fun r => mask31 (c r).val) :=
    uPr_congr fun pool => poolMasks_event_iff hI W pool A
  have e2 : uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
      = uPr (Fin n → Fin (2 ^ 130))
        (fun pool => (AkitaAnnulus.firstW W ((List.ofFn pool).filter (accB F))).isSome) :=
    uPr_congr fun pool => by rw [poolMasks_eq, Option.isSome_map]
  rw [e1, e2]
  exact h

omit hI in
/-- The pool gives `W` masks iff at least `W` of its candidates are accepted. -/
theorem poolMasks_isSome_iff {n : ℕ} (W : ℕ) (pool : Fin n → Fin (2 ^ 130)) :
    (poolMasks F W pool).isSome ↔ W ≤ #(univ.filter fun i => accB F (pool i) = true) := by
  rw [poolMasks_eq, Option.isSome_map, AkitaAnnulus.success_iff]

/-- **Pool run-out.** If at least `accFloor` masks are accepted and the count of
`AkitaFilter.pool_runout_*` holds for `(n, W)`, the pool gives fewer than `W` masks with
probability at most `2^-79`. Out-of-range candidates are counted as rejected, as in
`poolMasks`. -/
theorem runout_le {n W : ℕ} (hfloor : AkitaFilter.accFloor ≤ #I)
    (hrun : ∀ Acc : Finset (Fin (2 ^ 130)), AkitaFilter.accFloor ≤ #Acc →
      #(AkitaFilter.poolFail Acc n W) * 2 ^ 79 ≤ Fintype.card (Fin (2 ^ 130)) ^ n) :
    uPr (Fin n → Fin (2 ^ 130)) (fun a => ¬ (poolMasks F W a).isSome) ≤ 1 / 2 ^ 79 := by
  set Acc : Finset (Fin (2 ^ 130)) := univ.filter fun c => accB F c = true with hAcc
  have hcA : #Acc = #I := by rw [hAcc, ← AkitaAnnulus.cardP_eq, card_accB hI]
  have h1 := hrun Acc (by rw [hcA]; exact hfloor)
  have hfail : AkitaAnnulus.cardP (fun a : Fin n → Fin (2 ^ 130) => ¬ (poolMasks F W a).isSome)
      = #(AkitaFilter.poolFail Acc n W) := by
    rw [AkitaAnnulus.cardP_eq]
    unfold AkitaFilter.poolFail
    refine congrArg card (Finset.ext fun a => ?_)
    simp only [mem_filter, mem_univ, true_and, poolMasks_isSome_iff W a, not_le, hAcc]
  have hT : Fintype.card (Fin n → Fin (2 ^ 130)) = Fintype.card (Fin (2 ^ 130)) ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin n]
  have hTpos : (0 : ℝ) < Fintype.card (Fin n → Fin (2 ^ 130)) := by
    exact_mod_cast Fintype.card_pos
  rw [← uPr_bridge, AkitaAnnulus.uPr_eq, hfail, div_le_div_iff₀ hTpos (by positivity)]
  have h2 : (#(AkitaFilter.poolFail Acc n W) : ℝ) * 2 ^ 79
      ≤ Fintype.card (Fin n → Fin (2 ^ 130)) := by
    rw [hT]
    exact_mod_cast h1
  linarith

/-- **`PoolLaw` for a filter with accepted set `I`**, with constant `1 − 2^-79` and no inner
ratio: `(1 − 2^-79) · #{m ∈ I^W | A(m)} ≤ #I^W · Pr[the pool gives m ∈ I^W, and A(m)]`. -/
theorem poolLaw_exact {n W : ℕ} (hfloor : AkitaFilter.accFloor ≤ #I)
    (hrun : ∀ Acc : Finset (Fin (2 ^ 130)), AkitaFilter.accFloor ≤ #Acc →
      #(AkitaFilter.poolFail Acc n W) * 2 ^ 79 ≤ Fintype.card (Fin (2 ^ 130)) ^ n) :
    PoolLaw F I W n (1 - 1 / 2 ^ 79) := by
  intro A
  have hne' : Nonempty (Fin n → Fin (2 ^ 130)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hex := poolMasks_exact hI n W A
  have hrunout := runout_le hI hfloor hrun
  have hS : 1 - 1 / 2 ^ 79 ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome) := by
    have hnot := AkitaAnnulus.uPr_not (Fin n → Fin (2 ^ 130)) fun a => (poolMasks F W a).isSome
    rw [uPr_bridge, uPr_bridge] at hnot
    linarith
  have hK : (0 : ℝ) ≤ #((Fintype.piFinset fun _ : Fin W => I).filter A) := by positivity
  calc (1 - 1 / 2 ^ 79) * (#((Fintype.piFinset fun _ : Fin W => I).filter A) : ℝ)
      ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => I).filter A) := mul_le_mul_of_nonneg_right hS hK
    _ = (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a =>
        ∃ m, poolMasks F W a = some m ∧ (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ A m) := by
      rw [← hex, mul_comm]

end Law

/-- **The sampling law of one attempt under the exact filter.** The accepted set
`O = {ρ ≤ 13}` of the shell is nonempty and isotropic, and one attempt with a pool of `n`
candidates gives `W` masks independent and uniform on `O` up to the factor `g`:
`g · #{m ∈ O^W | A(m)} ≤ #O^W · Pr[the pool gives m, and A(m)]` for every event `A`. This is
`MaskLaw` of `Terminal.lean` with `Outer` for `Inner` and the one filter `outerFilter`. -/
def MaskLawExact (W n : ℕ) (g : ℝ) : Prop :=
  ∃ I : Finset (Fin 128 → ℤ), (∀ c, c ∈ I ↔ Shell31 c ∧ Outer c) ∧ I.Nonempty ∧ Isotropic I ∧
    PoolLaw outerFilter I W n g

theorem card_cand : Fintype.card (Fin (2 ^ 130)) = 2 ^ 130 := Fintype.card_fin _

/-- **The mask law of the exact filter at L4**: pool of 172 candidates, 8 masks,
`g_8 = 1 − 2^-79`. No open hypothesis. -/
theorem maskLawExact_L4 : MaskLawExact 8 172 (1 - 1 / 2 ^ 79) :=
  ⟨outerMasks, mem_outerMasks, outerMasks_nonempty, outerMasks_isotropic,
    poolLaw_exact (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L4 card_cand Acc h⟩

/-- **The mask law of the exact filter at L5**: pool of 165 candidates, 7 masks,
`g_7 = 1 − 2^-79`. -/
theorem maskLawExact_L5 : MaskLawExact 7 165 (1 - 1 / 2 ^ 79) :=
  ⟨outerMasks, mem_outerMasks, outerMasks_nonempty, outerMasks_isotropic,
    poolLaw_exact (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L5 card_cand Acc h⟩

/-- **The mask law of the exact filter at T**: pool of 151 candidates, 5 masks,
`g_5 = 1 − 2^-79`. -/
theorem maskLawExact_T : MaskLawExact 5 151 (1 - 1 / 2 ^ 79) :=
  ⟨outerMasks, mem_outerMasks, outerMasks_nonempty, outerMasks_isotropic,
    poolLaw_exact (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_T card_cand Acc h⟩

/-- The exact product law at the three levels, as an identity: with `O` the accepted set,
`Pr[the pool gives m, and A(m)] · #O^W = Pr[the pool gives W masks] · #{m ∈ O^W | A(m)}`. -/
theorem poolMasks_outer_exact (n W : ℕ) (A : (Fin W → Fin 128 → ℤ) → Prop) :
    uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks outerFilter W a = some m ∧
        (m ∈ Fintype.piFinset fun _ : Fin W => outerMasks) ∧ A m) * (#outerMasks : ℝ) ^ W
      = uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks outerFilter W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => outerMasks).filter A) :=
  poolMasks_exact (F := outerFilter) mem_outerMasks n W A

/-- The three run-out bounds for the exact filter: the pool gives fewer than `W` masks with
probability at most `2^-79`. -/
theorem runout_outer :
    uPr (Fin 172 → Fin (2 ^ 130)) (fun a => ¬ (poolMasks outerFilter 8 a).isSome) ≤ 1 / 2 ^ 79 ∧
    uPr (Fin 165 → Fin (2 ^ 130)) (fun a => ¬ (poolMasks outerFilter 7 a).isSome) ≤ 1 / 2 ^ 79 ∧
    uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ¬ (poolMasks outerFilter 5 a).isSome) ≤ 1 / 2 ^ 79 :=
  ⟨runout_le (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L4 card_cand Acc h,
    runout_le (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_L5 card_cand Acc h,
    runout_le (F := outerFilter) mem_outerMasks accFloor_le_outerMasks
      fun Acc h => AkitaFilter.pool_runout_T card_cand Acc h⟩

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

/-! ## 4. The terminal exhaustion row for the exact filter -/

/-- One terminal attempt on a legal `S_T` with `E(S_T) ≤ x` is admitted with probability at
least `g (1 − 31 x / cap_T)`, for one filter `F` with the sampling law `PoolLaw F I 5 151 g` on a
nonempty isotropic set `I`. The statement of `admT_prob` of `Terminal.lean` with the law of one
filter in place of `MaskLaw`; the proof below the first line is `terminal/part4_exhaust.lean`
lines 463 to 540, copied by `masklawexact/build.sh`. -/
theorem admT_prob_of {g : ℝ} (F : Filter) {I : Finset (Fin 128 → ℤ)} (hne : I.Nonempty)
    (hI : Isotropic I) (hlaw : PoolLaw F I 5 151 g) (hg : 0 ≤ g) (s : St 6)
    (hs : Legal6 s) {x : ℝ} (hE : ET s ≤ x) :
    g * (1 - 31 * x / 1135350370) ≤ uPr (At 6) (admT F s) := by
  have hlaw' := hlaw (fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
  have hI0 : (0 : ℝ) < (#I : ℝ) ^ 5 := by
    have : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
    positivity
  have hmono : uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin 5 => I) ∧
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ uPr (At 6) (admT F s) :=
    uPr_mono fun a ⟨m, hm, _, hcap⟩ => admT_of_cap F s hs a m hm hcap
  have hsum := iso_normSq hI hne 5 128 (cells lay5 noBin s)
  have hEn : ET s = ((∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j : ℤ) : ℝ) :=
    energy_rows 5 128 (cells lay5 noBin s)
  set En : ℤ := ∑ p : Fin 128, ∑ r : Fin 5, ∑ j,
      pack (cells lay5 noBin s (r.val * 128 + p.val)) j
        * pack (cells lay5 noBin s (r.val * 128 + p.val)) j with hEnd
  set Pi5 := Fintype.piFinset fun _ : Fin 5 => I with hPi5
  have hcardPi5 : (#Pi5 : ℝ) = (#I : ℝ) ^ 5 := by
    rw [hPi5, Fintype.card_piFinset]
    simp
  have hbad : (1135350370 : ℤ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℤ) ^ 5 * (31 * En) := by
    rw [← hsum]
    calc (1135350370 : ℤ) * #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
        = ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370), 1135350370 := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ m ∈ Pi5.filter (fun m =>
            ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370),
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum fun m hm => (not_le.1 (mem_filter.1 hm).2).le
      _ ≤ ∑ m ∈ Pi5, normSq (foldZ (P := 128) m (cells lay5 noBin s)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            unfold normSq
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (#(Pi5.filter fun m =>
      normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
      + #(Pi5.filter fun m => ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      = (#I : ℝ) ^ 5 := by
    rw [← hcardPi5]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hbad' : (1135350370 : ℝ) * #(Pi5.filter fun m =>
      ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370)
      ≤ (#I : ℝ) ^ 5 * (31 * x) := by
    have h1 : ((1135350370 : ℤ) * #(Pi5.filter fun m =>
        ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) : ℝ)
        ≤ (((#I : ℤ) ^ 5 * (31 * En) : ℤ) : ℝ) := by exact_mod_cast hbad
    push_cast at h1
    have h2 : (#I : ℝ) ^ 5 * (31 * (En : ℝ)) ≤ (#I : ℝ) ^ 5 * (31 * x) :=
      mul_le_mul_of_nonneg_left (by rw [← hEn]; linarith) hI0.le
    linarith
  have hgood : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
      ≤ #(Pi5.filter fun m => normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
    have e : (#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)
        = (#I : ℝ) ^ 5 - (#I : ℝ) ^ 5 * (31 * x) / 1135350370 := by ring
    rw [e]
    have h3 : (#I : ℝ) ^ 5 * (31 * x) / 1135350370
        ≥ #(Pi5.filter fun m =>
          ¬ normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
      rw [ge_iff_le, le_div_iff₀ (by norm_num)]
      linarith
    linarith
  have h4 : (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
      ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := by
    calc (#I : ℝ) ^ 5 * (g * (1 - 31 * x / 1135350370))
        = g * ((#I : ℝ) ^ 5 * (1 - 31 * x / 1135350370)) := by ring
      _ ≤ g * #(Pi5.filter fun m =>
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) :=
          mul_le_mul_of_nonneg_left hgood hg
      _ ≤ (#I : ℝ) ^ 5 * uPr (Fin 151 → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F 5 a = some m ∧
            m ∈ Pi5 ∧
            normSq (foldZ (P := 128) m (cells lay5 noBin s)) ≤ 1135350370) := by
          convert hlaw'
      _ ≤ (#I : ℝ) ^ 5 * uPr (At 6) (admT F s) := mul_le_mul_of_nonneg_left hmono hI0.le
  exact le_of_mul_le_mul_left h4 hI0

/-- Row `T_Tex` of `Model.lean` for the one filter of the edited protocol: for every legal `S_T`
with `E(S_T) ≤ x_T`, all 4,096 terminal attempts are rejected with probability at most `τ`.
This is `RowTex` with `F = outerFilter` in place of "every `F : Filter`". -/
def RowTexExact (xT τ : ℝ) : Prop :=
  ∀ s : St 6, Legal6 s → ET s ≤ xT →
    uPr (Fin 4096 → At 6) (fun a => ∀ k, ¬ admT outerFilter s (a k)) ≤ τ

/-- **Row `T_Tex` for the exact filter** (completeness-v2.md Section 7.7, completeness.md Lemmas
7.8 and 7.10) with `g_5 = 1 − 2^-79`: for every legal `S_T` with `E(S_T) ≤ x_T ≤ 36,098,785`,
all 4,096 terminal attempts are rejected with probability at most
`(1 − g_5 (1 − 31 x_T/cap_T))^4096 ≤ 2·10⁻²⁶`. No hypothesis. -/
theorem rowTexExact {xT : ℝ} (hx : xT ≤ 36098785) : RowTexExact xT (2 / 10 ^ 26) := by
  intro s hs hE
  obtain ⟨I, -, hne, hI, hlaw⟩ := maskLawExact_T
  have hg : (0.999999 : ℝ) ≤ 1 - 1 / 2 ^ 79 := by norm_num
  have hp := admT_prob_of outerFilter hne hI hlaw (le_trans (by norm_num) hg) s hs (hE.trans hx)
  have hp1 := uPr_le_one (admT outerFilter s)
  have hlow : (0.014346 : ℝ) ≤ uPr (At 6) (admT outerFilter s) := by
    refine le_trans ?_ hp
    have h1 : (0.999999 : ℝ) * (1 - 31 * 36098785 / 1135350370)
        ≤ (1 - 1 / 2 ^ 79) * (1 - 31 * 36098785 / 1135350370) :=
      mul_le_mul_of_nonneg_right hg (by norm_num)
    refine le_trans ?_ h1
    norm_num
  rw [uPr_exhaust]
  refine (pow_le_pow_left₀ (by linarith)
    (by linarith : 1 - uPr (At 6) (admT outerFilter s) ≤ 1 - 0.014346) 4096).trans ?_
  have h1 : ((1 : ℝ) - 0.014346) ^ 16 ≤ 0.79359 := by norm_num
  have h2 : (0.79359 : ℝ) ^ 16 ≤ 0.02475 := by norm_num
  have h3 : (0.02475 : ℝ) ^ 16 ≤ 2 / 10 ^ 26 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 0.014346) ^ 16 := pow_nonneg (by norm_num) 16
  calc ((1 : ℝ) - 0.014346) ^ 4096 = ((((1 : ℝ) - 0.014346) ^ 16) ^ 16) ^ 16 := by
        rw [← pow_mul, ← pow_mul]
    _ ≤ ((0.79359 : ℝ) ^ 16) ^ 16 :=
        pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
    _ ≤ (0.02475 : ℝ) ^ 16 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
    _ ≤ 2 / 10 ^ 26 := h3

/-- Row `T_Tex` for the exact filter at the table value `10⁻¹²` and the threshold
`x_T = 36,098,785`. -/
theorem rowTexExact_table : RowTexExact 36098785 0.000000000001 := fun s h1 h2 =>
  (rowTexExact le_rfl s h1 h2).trans (by norm_num)

end C1

end AkitaOffset

end

/-! # Restated: `Encoding.lean`, the model part -/

open Finset
open scoped Classical

noncomputable section

namespace AkitaOffset

namespace C1

open OffsetDigit

variable {b : ℕ}

theorem wLog_nonneg (j : ℕ) : 0 ≤ wLog j := by
  unfold wLog
  split_ifs <;> norm_num

theorem lowDigit2_sq (y : ℤ) : lowDigit 2 y ^ 2 ≤ 1 := by
  have h : lowDigit 2 y = (y + 1) % 2 - 1 := rfl
  rcases Int.emod_two_eq_zero_or_one (y + 1) with h1 | h1 <;> rw [h, h1] <;> norm_num

theorem top2_bounds {N y : ℤ} (hlo : -(2 * N - 1) ≤ y) (hhi : y ≤ 0) :
    -(N - 1) ≤ top 2 y ∧ top 2 y ≤ 0 := by
  have h : top 2 y = (y + 1) / 2 := top_eq (by norm_num) y
  rw [h]
  constructor <;> omega

theorem top2_iter (k : ℕ) : ∀ {N y : ℤ}, -(2 ^ k * N - 1) ≤ y → y ≤ 0 →
    -(N - 1) ≤ (top 2)^[k] y ∧ (top 2)^[k] y ≤ 0 := by
  induction k with
  | zero =>
    intro N y h1 h2
    simp only [pow_zero, one_mul] at h1
    exact ⟨h1, h2⟩
  | succ k ih =>
    intro N y h1 h2
    rw [Function.iterate_succ_apply]
    have h := top2_bounds (N := 2 ^ k * N) (y := y) (by rw [pow_succ] at h1; linarith) h2
    exact ih h.1 h.2

theorem fieldRep2_bounds (v : Zq) :
    -(2 ^ 31 * 2 - 1) ≤ fieldRep 2 32 v ∧ fieldRep 2 32 v ≤ 0 := by
  have hv := ZMod.val_lt v
  have hq : (q : ℤ) = 4294967197 := rfl
  have hq2 : ((q / 2 : ℕ) : ℤ) = 2147483598 := rfl
  have hs : ∑ i ∈ range 32, (half 2 - 1) * ((2 : ℕ) : ℤ) ^ i = 0 := by
    have h0 : half 2 - 1 = 0 := rfl
    simp [h0]
  unfold fieldRep
  rw [hs, hq2]
  split_ifs with h
  · have := min_le_left (0 : ℤ) 2147483598
    constructor <;> omega
  · constructor <;> omega

theorem bin_digit_sq (v : Zq) (i : ℕ) : digit 2 32 (fieldRep 2 32 v) i ^ 2 ≤ 1 := by
  unfold digit
  split_ifs
  · exact lowDigit2_sq _
  · have h := fieldRep2_bounds v
    have h2 := top2_iter 31 (N := 2) h.1 h.2
    show ((top 2)^[31] (fieldRep 2 32 v)) ^ 2 ≤ 1
    nlinarith [h2.1, h2.2]

theorem sum_range_mul' (f : ℕ → ℤ) (k : ℕ) :
    ∀ n, ∑ m ∈ range (n * k), f m = ∑ p ∈ range n, ∑ d ∈ range k, f (p * k + d)
  | 0 => by simp
  | n + 1 => by rw [Nat.succ_mul, sum_range_add, sum_range_succ, sum_range_mul' f k n]

section Cells4

variable (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (S : Wit 512 (12 + 96) (384 + 384))

theorem cells4_resp (p : Fin 512) (d : ℕ) (hd : d < 2) (k : Fin 128) :
    cells lay4 bl S (p.val * 2 + d) k = digit 32 2 (S.y p k) d := by
  have hp := p.isLt
  have h0 : p.val * 2 + d < 512 * 2 := by omega
  have h1 : (p.val * 2 + d) / 2 = p.val := by omega
  have h2 : (p.val * 2 + d) % 2 = d := by omega
  simp only [cells, lay4, h0, ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_field (f : Fin (12 + 96)) (d : ℕ) (hd : d < 7) (k : Fin 128) :
    cells lay4 bl S (512 * 2 + (f.val * 7 + d)) k
      = digit 32 7 (fieldRep 32 7 (S.fld f k)) d := by
  have hf := f.isLt
  have h0 : ¬ 512 * 2 + (f.val * 7 + d) < 512 * 2 := by omega
  have h0' : 512 * 2 + (f.val * 7 + d) - 512 * 2 < (12 + 96) * 7 := by omega
  have h1 : (512 * 2 + (f.val * 7 + d) - 512 * 2) / 7 = f.val := by omega
  have h2 : (512 * 2 + (f.val * 7 + d) - 512 * 2) % 7 = d := by omega
  simp only [cells, lay4, h0, h0', ↓reduceDIte, h1, h2, Fin.eta]

theorem cells4_bin_sq (n : ℕ) (hn : 1780 ≤ n) (k : Fin 128) : cells lay4 bl S n k ^ 2 ≤ 1 := by
  unfold cells
  split_ifs with a b c
  · exact absurd a (by simp only [lay4]; omega)
  · exact absurd b (by simp only [lay4]; omega)
  · exact bin_digit_sq _ _
  · norm_num

end Cells4

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The packing map at a vertex, and the shift of the ring product -/

theorem itePos {α : Type*} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by simp [h]

theorem iteNeg {α : Type*} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by simp [h]

/-- The first logical digit that committed coordinate `p` reads. -/
def a1 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val < 16 then 4 * p.val else if p.val < 64 then 4 * (p.val % 16) + p.val / 16
      else if p.val < 80 then 4 * (p.val - 48) else 4 * (p.val % 16) + (8 - p.val / 16)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

/-- The second logical digit that committed coordinate `p` reads, when it reads two. -/
def a2 (p : Fin 128) : Fin 128 :=
  ⟨(if p.val < 16 then 4 * p.val + 1
      else if p.val < 64 then 4 * (p.val % 16 + 16) + (4 - p.val / 16)
      else if p.val < 80 then 4 * (p.val - 48) + 1
      else 4 * (p.val % 16 + 16) + (p.val / 16 - 4)) % 128,
    Nat.mod_lt _ (by norm_num)⟩

def e1 (p : Fin 128) : ℤ := if 80 ≤ p.val then -1 else 1

def e2 (p : Fin 128) : ℤ := if p.val < 16 ∨ (64 ≤ p.val ∧ p.val < 80) then 0 else 1

/-- The committed coordinate that reads the same two digits as `p` with the other sign pattern
(`orbit.md`: "the conjugate pair"). -/
def th (p : Fin 128) : Fin 128 :=
  ⟨(if 16 ≤ p.val ∧ p.val < 64 ∨ 80 ≤ p.val then p.val % 16 + 16 * (8 - p.val / 16)
      else p.val) % 128, Nat.mod_lt _ (by norm_num)⟩

theorem pc_two : ∀ a p : Fin 128,
    pc a p = (if a = a1 p then e1 p else 0) + (if a = a2 p then e2 p else 0) := by
  decide +kernel

theorem pair_geo : ∀ p : Fin 128, th (th p) = p ∧ a1 (th p) = a1 p ∧ a2 (th p) = a2 p ∧
    (e2 p = 0 → th p = p ∧ uvec p = 1 ∧ e1 p = 1) ∧
    (e2 p ≠ 0 → e2 p = 1 ∧ e2 (th p) = 1 ∧ e1 (th p) = -e1 p ∧ (e1 p = 1 ∨ e1 p = -1) ∧
      ((uvec p = 2 ∧ uvec (th p) = 0) ∨ (uvec p = 0 ∧ uvec (th p) = 2))) := by
  decide +kernel

theorem pack_two (l : Fin 128 → ℤ) (p : Fin 128) :
    pack l p = e1 p * l (a1 p) + e2 p * l (a2 p) := by
  rw [pack_eq]
  simp only [pc_two, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
    ↓reduceIte]

theorem vert_aux {e x y : ℤ} (he : e = 1 ∨ e = -1) (hx : x = 16 ∨ x = -16)
    (hy : y = 16 ∨ y = -16) :
    (|e * x + y| = 32 ∧ -e * x + y = 0) ∨ (e * x + y = 0 ∧ |-e * x + y| = 32) := by
  rcases he with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- At a vertex `l ∈ {±16}^128` the committed cell is `16 uZ` up to a permutation and signs. -/
theorem pack_vertex (l : Fin 128 → ℤ) (hl : ∀ n, l n = 16 ∨ l n = -16) :
    ∃ π : Equiv.Perm (Fin 128), ∀ p, |pack l p| = 16 * uZ (π p) := by
  have key : ∀ p, e2 p ≠ 0 →
      (|pack l p| = 32 ∧ pack l (th p) = 0) ∨ (pack l p = 0 ∧ |pack l (th p)| = 32) := by
    intro p hp
    obtain ⟨-, h1, h2, -, h3⟩ := pair_geo p
    obtain ⟨h4, h5, h6, h7, -⟩ := h3 hp
    rw [pack_two l p, pack_two l (th p), h1, h2, h4, h5, h6, one_mul]
    exact vert_aux h7 (hl _) (hl _)
  let f : Fin 128 → Fin 128 := fun p =>
    if e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2) then th p else p
  have hf : Function.Involutive f := by
    intro p
    by_cases hp : e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2)
    · obtain ⟨h0, -, -, -, h3⟩ := pair_geo p
      obtain ⟨-, h5, -, -, h8⟩ := h3 hp.1
      have hq : e2 (th p) ≠ 0 ∧ (pack l (th p) = 0 ↔ uvec (th p) = 2) := by
        refine ⟨by rw [h5]; norm_num, ?_⟩
        rcases key p hp.1 with ⟨k1, k2⟩ | ⟨k1, k2⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
        · have := hp.2.2 u1
          rw [this] at k1
          norm_num at k1
        · simp [k2, u2]
        · rw [k1, u1] at hp
          rw [u2]
          have : pack l (th p) ≠ 0 := fun h => by
            rw [h] at k2
            norm_num at k2
          simp [this]
        · have := hp.2.1 k1
          omega
      show f (f p) = p
      have e : f p = th p := itePos hp _ _
      rw [e]
      show (if e2 (th p) ≠ 0 ∧ (pack l (th p) = 0 ↔ uvec (th p) = 2) then th (th p) else th p) = p
      rw [itePos hq _ _, h0]
    · show f (f p) = p
      have e : f p = p := iteNeg hp _ _
      rw [e, e]
  refine ⟨hf.toPerm f, fun p => ?_⟩
  show |pack l p| = 16 * uZ (f p)
  unfold uZ
  obtain ⟨-, -, -, h2, h3⟩ := pair_geo p
  by_cases h0 : e2 p = 0
  · obtain ⟨-, hu, he⟩ := h2 h0
    have e : f p = p := iteNeg (fun h => h.1 h0) _ _
    rw [e, hu, pack_two, h0, he]
    rcases hl (a1 p) with h | h <;> rw [h] <;> norm_num
  · obtain ⟨-, -, -, -, h8⟩ := h3 h0
    by_cases hp : e2 p ≠ 0 ∧ (pack l p = 0 ↔ uvec p = 2)
    · have e : f p = th p := itePos hp _ _
      rw [e]
      rcases key p h0 with ⟨k1, -⟩ | ⟨k1, -⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · have := hp.2.2 u1
        rw [this] at k1
        norm_num at k1
      · rw [k1, u2]
        norm_num
      · rw [k1, u2]
        norm_num
      · have := hp.2.1 k1
        omega
    · have e : f p = p := iteNeg hp _ _
      rw [e]
      rcases key p h0 with ⟨k1, -⟩ | ⟨k1, -⟩ <;> rcases h8 with ⟨u1, u2⟩ | ⟨u1, u2⟩
      · rw [k1, u1]
        norm_num
      · exact absurd ⟨h0, fun h => by rw [h] at k1; norm_num at k1, fun h => by omega⟩ hp
      · exact absurd ⟨h0, fun _ => u1, fun _ => k1⟩ hp
      · rw [k1, u1]
        norm_num

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The shift is a signed permutation of the cell -/

def sig (k i : Fin 128) : Fin 128 := ⟨(k.val + 128 - i.val) % 128, Nat.mod_lt _ (by norm_num)⟩

def sg (k i : Fin 128) : ℤ := if i.val ≤ k.val then 1 else -1

theorem shiftT_eq (s : Fin 128 → ℤ) (i k : Fin 128) : shiftT s i k = sg k i * s (sig k i) := by
  have hi := i.isLt
  have hk := k.isLt
  unfold shiftT
  rw [Fintype.sum_eq_single (sig k i)]
  · have h1 : (i.val + (sig k i).val) % 128 = k.val := by
      show (i.val + (k.val + 128 - i.val) % 128) % 128 = k.val
      omega
    rw [itePos h1]
    unfold sg
    by_cases h : i.val ≤ k.val
    · have h2 : i.val + (sig k i).val < 128 := by
        show i.val + (k.val + 128 - i.val) % 128 < 128
        omega
      rw [itePos h2, itePos h, one_mul]
    · have h2 : ¬ i.val + (sig k i).val < 128 := by
        show ¬ i.val + (k.val + 128 - i.val) % 128 < 128
        omega
      rw [iteNeg h2, iteNeg h]
      ring
  · intro j hj
    refine iteNeg (fun h => hj (Fin.ext ?_)) _ _
    show j.val = (k.val + 128 - i.val) % 128
    have := j.isLt
    omega

theorem sig_invol (k : Fin 128) : Function.Involutive (sig k) := fun i =>
  Fin.ext (by
    show (k.val + 128 - (k.val + 128 - i.val) % 128) % 128 = i.val
    have := i.isLt
    have := k.isLt
    omega)

/-- The matrix of `l ↦ (i ↦ shiftT (pack l) i k)`. -/
def Ak (k i n : Fin 128) : ℤ := sg k i * pc n (sig k i)

theorem cell_eq (k : Fin 128) (l : Fin 128 → ℤ) (i : Fin 128) :
    shiftT (pack l) i k = ∑ n, Ak k i n * l n := by
  rw [shiftT_eq, pack_eq, mul_sum]
  exact sum_congr rfl fun n _ => by
    unfold Ak
    ring

theorem abs_cell (k : Fin 128) (l : Fin 128 → ℤ) (i : Fin 128) :
    |shiftT (pack l) i k| = |pack l (sig k i)| := by
  rw [shiftT_eq, abs_mul]
  unfold sg
  split_ifs <;> simp

theorem cell_sq_sum (k : Fin 128) (l : Fin 128 → ℤ) :
    ∑ i, shiftT (pack l) i k ^ 2 = ∑ p, pack l p ^ 2 := by
  have h : ∀ i, shiftT (pack l) i k ^ 2 = pack l (sig k i) ^ 2 := fun i => by
    rw [← sq_abs, abs_cell, sq_abs]
  simp only [h]
  exact Equiv.sum_comp (sig_invol k).toPerm fun p => pack l p ^ 2

/-- `orbit.md`, "First ceiling": seven cells with logical digits in `[−16, 16]`, shifted, are
dominated by the vertex. -/
theorem cells_dominated (k : Fin 128) (l : Fin 7 → Fin 128 → ℤ) (hl : ∀ r n, |l r n| ≤ 16) :
    Dominated fun r i => shiftT (pack (l r)) i k := by
  have e : (fun r i => shiftT (pack (l r)) i k) = fun r i => ∑ n, Ak k i n * l r n :=
    funext fun r => funext fun i => cell_eq k (l r) i
  rw [e]
  refine dominated_of_matrix (fun _ => Ak k) (fun l' hl' r => ?_) l hl
  obtain ⟨π, hπ⟩ := pack_vertex (l' r) (hl' r)
  refine ⟨(sig_invol k).toPerm.trans π, fun i => ?_⟩
  rw [← cell_eq, abs_cell, hπ]
  show 16 * uZ (π (sig k i)) = |16 * uZ (π (sig k i))|
  rw [abs_of_nonneg]
  unfold uZ
  positivity

/-! ## The digits of a legal `S_4` -/

theorem lowDigit32_abs (x : ℤ) : |lowDigit 32 x| ≤ 16 := by
  have h : lowDigit 32 x = (x + 16) % 32 - 16 := rfl
  rw [h, abs_le]
  constructor <;> omega

theorem half_32 : half 32 = 16 := rfl

theorem top32_bound {x B B' : ℤ} (h : -B ≤ x ∧ x ≤ B) (hB : B + 16 ≤ 32 * B') :
    -B' ≤ top 32 x ∧ top 32 x ≤ B' := by
  rw [top_eq (by norm_num), half_32]
  push_cast
  constructor <;> omega

theorem top6_abs {x : ℤ} (h : -4294967296 ≤ x ∧ x ≤ 4294967296) : |(top 32)^[6] x| ≤ 16 := by
  have h1 := top32_bound h (B' := 134217729) (by norm_num)
  have h2 := top32_bound h1 (B' := 4194305) (by norm_num)
  have h3 := top32_bound h2 (B' := 131073) (by norm_num)
  have h4 := top32_bound h3 (B' := 4097) (by norm_num)
  have h5 := top32_bound h4 (B' := 129) (by norm_num)
  have h6 := top32_bound h5 (B' := 5) (by norm_num)
  show |top 32 (top 32 (top 32 (top 32 (top 32 (top 32 x)))))| ≤ 16
  rw [abs_le]
  constructor <;> linarith [h6.1, h6.2]

theorem digit7_abs (v : Zq) (d : ℕ) : |digit 32 7 (fieldRep 32 7 v) d| ≤ 16 := by
  unfold digit
  split_ifs
  · exact lowDigit32_abs _
  · exact top6_abs (fieldRep_bound 32 7 v)

theorem abs_le_one_of_sq {x : ℤ} (h : x ^ 2 ≤ 1) : |x| ≤ 1 :=
  abs_le.2 ⟨by nlinarith, by nlinarith⟩

/-- Rows 0 to 6 of a legal `S_4` (response digits, field digits, the first binary cells) have
logical digits in `[−16, 16]`. -/
theorem cells4_abs (bl : Fin 192 × Fin 128 → Fin (384 + 384) × Fin 32) (s : St 4)
    (hs : Legal4 s) (n : ℕ) (j : Fin 128) : |cells lay4 bl s n j| ≤ 16 := by
  by_cases h1 : n < 1024
  · obtain ⟨m, hm, e, he, rfl⟩ : ∃ m < 512, ∃ e < 2, n = m * 2 + e :=
      ⟨n / 2, by omega, n % 2, by omega, by omega⟩
    rw [show cells lay4 bl s (m * 2 + e) j = digit 32 2 (Wit.y s ⟨m, hm⟩ j) e from
      cells4_resp bl s ⟨m, hm⟩ e he j]
    interval_cases e
    · rw [show digit 32 2 (Wit.y s ⟨m, hm⟩ j) 0 = lowDigit 32 (Wit.y s ⟨m, hm⟩ j) by
        simp [digit]]
      exact lowDigit32_abs _
    · rw [show digit 32 2 (Wit.y s ⟨m, hm⟩ j) 1 = top 32 (Wit.y s ⟨m, hm⟩ j) by simp [digit],
        top_eq (by norm_num), half_32]
      have h := hs ⟨m, hm⟩ j
      push_cast
      rw [abs_le]
      constructor <;> omega
  · by_cases h2 : n < 1780
    · obtain ⟨f, hf, d, hd, rfl⟩ : ∃ f < 12 + 96, ∃ d < 7, n = 512 * 2 + (f * 7 + d) :=
        ⟨(n - 1024) / 7, by omega, (n - 1024) % 7, by omega, by omega⟩
      rw [show cells lay4 bl s (512 * 2 + (f * 7 + d)) j =
          digit 32 7 (fieldRep 32 7 (Wit.fld s ⟨f, hf⟩ j)) d from
        cells4_field bl s ⟨f, hf⟩ d hd j]
      exact digit7_abs _ _
    · have := abs_le_one_of_sq (cells4_bin_sq bl s n (by omega) j)
      linarith

/-! ## One attempt of L4 -/

/-- Row `r < 7` of position `c.1`, shifted for coordinate `c.2`. -/
def ycell (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (r : Fin 7) (i : Fin 128) : ℤ :=
  shiftT (pack (cells lay4 bl s (r.val * 256 + c.1.val))) i c.2

/-- The last row of position `c.1`, shifted for coordinate `c.2`. -/
def xcell (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (i : Fin 128) : ℤ :=
  shiftT (pack (cells lay4 bl s (7 * 256 + c.1.val))) i c.2

theorem z4_eq (bl : BinLay) (s : St 4) (m : Fin 8 → Fin 128 → ℤ) (p : Fin 256) (k : Fin 128) :
    z4 bl s m p k =
      Zrow (ycell bl s (p, k)) (xcell bl s (p, k)) (fun r => m r.castSucc, m (Fin.last 7)) := by
  unfold z4 foldZ Zrow ycell xcell
  rw [Fin.sum_univ_castSucc]
  simp only [negMul_eq, dot, Fin.val_castSucc, Fin.val_last]

theorem ycell_dominated (bl : BinLay) (s : St 4) (hs : Legal4 s) (c : Fin 256 × Fin 128) :
    Dominated (ycell bl s c) :=
  cells_dominated c.2 (fun r => cells lay4 bl s (r.val * 256 + c.1.val))
    fun _ n => cells4_abs bl s hs _ n

theorem ycell_abs (bl : BinLay) (s : St 4) (hs : Legal4 s) (c : Fin 256 × Fin 128) (r : Fin 7)
    (i : Fin 128) : |ycell bl s c r i| ≤ 32 := by
  unfold ycell
  rw [abs_cell]
  exact pack_abs_le (fun a => cells4_abs bl s hs _ a) _

theorem xcell_abs (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) (i : Fin 128) :
    |xcell bl s c i| ≤ 2 := by
  unfold xcell
  rw [abs_cell]
  exact pack_abs_le
    (fun a => abs_le_one_of_sq (cells4_bin_sq bl s _ (by have := c.1.isLt; omega) a)) _

theorem xcell_sq (bl : BinLay) (s : St 4) (c : Fin 256 × Fin 128) :
    ∑ i, xcell bl s c i ^ 2 ≤ 224 := by
  unfold xcell
  rw [cell_sq_sum, pack_sq_sum, ← wLog_sum]
  refine sum_le_sum fun a _ => ?_
  have h := cells4_bin_sq bl s (7 * 256 + c.1.val) (by have := c.1.isLt; omega) a
  have := mul_le_mul_of_nonneg_left h (wLog_nonneg a.val)
  linarith

theorem rows_energy (N : ℕ → ℤ) (hN : ∀ m, 0 ≤ N m) :
    ∑ p : Fin 256, ∑ r : Fin 7, N (r.val * 256 + p.val) ≤ ∑ m ∈ range 2048, N m :=
  calc ∑ p : Fin 256, ∑ r : Fin 7, N (r.val * 256 + p.val)
      = ∑ r : Fin 7, ∑ p : Fin 256, N (r.val * 256 + p.val) := sum_comm
    _ = ∑ r ∈ range 7, ∑ d ∈ range 256, N (r * 256 + d) := by
        rw [Fin.sum_univ_eq_sum_range (fun r => ∑ p : Fin 256, N (r * 256 + p.val)) 7]
        exact sum_congr rfl fun r _ => Fin.sum_univ_eq_sum_range (fun d => N (r * 256 + d)) 256
    _ ≤ ∑ r ∈ range 8, ∑ d ∈ range 256, N (r * 256 + d) := by
        rw [sum_range_succ _ 7]
        exact le_add_of_nonneg_right (sum_nonneg fun d _ => hN _)
    _ = ∑ m ∈ range 2048, N m := (sum_range_mul' N 256 8).symm

/-- The seven-row energies of all coordinates add up to at most `128 E(S_4)`. -/
theorem ycell_energy (bl : BinLay) (s : St 4) :
    ∑ c, ∑ r, ∑ i, ((ycell bl s c r i : ℤ) : ℝ) ^ 2 ≤ 128 * E4 bl s := by
  have h1 : ∀ (c : Fin 256 × Fin 128) (r : Fin 7), ∑ i, ((ycell bl s c r i : ℤ) : ℝ) ^ 2 =
      ((∑ j, pack (cells lay4 bl s (r.val * 256 + c.1.val)) j ^ 2 : ℤ) : ℝ) := fun c r => by
    rw [← cell_sq_sum c.2]
    unfold ycell
    push_cast
    rfl
  simp only [h1]
  rw [Fintype.sum_prod_type]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  unfold E4 energy
  have h3 := (Int.cast_le (R := ℝ)).2 (rows_energy
    (fun m => ∑ j, pack (cells lay4 bl s m) j ^ 2) fun m => sum_nonneg fun j _ => sq_nonneg _)
  push_cast at h3 ⊢
  linarith

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## The encoding charge of one L4 attempt -/

theorem uPr_card {α : Type} [Fintype α] (A : α → Prop) :
    uPr α A = (#(univ.filter A) : ℝ) / Fintype.card α := rfl

/-- The probability on a product is the average over the second component. -/
theorem uPr_prod_avg {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (A : α × β → Prop) (f : β → ℝ) (hf : ∀ b, uPr α (fun a => A (a, b)) ≤ f b) :
    uPr (α × β) A * Fintype.card β ≤ ∑ b, f b := by
  have hα : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hβ : (0 : ℝ) < Fintype.card β := by exact_mod_cast Fintype.card_pos
  have hc : (#(univ.filter A) : ℝ) = ∑ b, (#(univ.filter fun a => A (a, b)) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [card_filter, ← univ_product_univ, sum_product_right]
    exact sum_congr rfl fun b _ => (card_filter _ _).symm
  have h1 : ∀ b, (#(univ.filter fun a => A (a, b)) : ℝ) =
      uPr α (fun a => A (a, b)) * Fintype.card α := fun b => by
    rw [uPr_card]
    field_simp
  rw [uPr_card, hc, Fintype.card_prod]
  simp only [h1]
  rw [← sum_mul]
  push_cast
  have e : (∑ b, uPr α fun a => A (a, b)) * (Fintype.card α : ℝ) /
      ((Fintype.card α : ℝ) * Fintype.card β) * Fintype.card β = ∑ b, uPr α fun a => A (a, b) := by
    field_simp
  rw [e]
  exact sum_le_sum fun b _ => hf b

/-- **Hypothesis (pool law, upper form).** On the event that the pool gives `W` masks, all in the
inner level set, the masks are at most as likely as `W` independent uniform draws from `I`.
`Annulus.lean` proves this as `AkitaAnnulus.poolMasks_inner_le` with `card_innC_tuples`, for
`I` the masks of weight 31 in the inner level set, under its hypothesis `MaskBij`. -/
def PoolUpper (F : Filter) (I : Finset (Fin 128 → ℤ)) (W n : ℕ) : Prop :=
  ∀ Q : (Fin W → Fin 128 → ℤ) → Prop,
    (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, Inner (m r)) ∧ Q m) ≤
      #((Fintype.piFinset fun _ : Fin W => I).filter Q)

/-- The masks as seven rows and the last row, the offsets by coordinate. -/
def splitAtt (x : Σ _ : Fin 256 → Fin 128 → Fin 64, Fin 8 → Fin 128 → ℤ) :
    ((Fin 7 → Fin 128 → ℤ) × (Fin 128 → ℤ)) × (Fin 256 × Fin 128 → Fin 64) :=
  ((fun r => x.2 r.castSucc, x.2 (Fin.last 7)), fun c => x.1 c.1 c.2)

theorem splitAtt_injective : Function.Injective splitAtt := by
  rintro ⟨o, m⟩ ⟨o', m'⟩ h
  have h1 : (fun r : Fin 7 => m r.castSucc) = fun r => m' r.castSucc := congrArg (·.1.1) h
  have h2 : m (Fin.last 7) = m' (Fin.last 7) := congrArg (·.1.2) h
  have h3 : (fun c : Fin 256 × Fin 128 => o c.1 c.2) = fun c => o' c.1 c.2 := congrArg (·.2) h
  have hm : m = m' := funext fun r => by
    rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
    · exact congrFun h1 j
    · exact h2
  have ho : o = o' := funext fun p => funext fun k => congrFun h3 (p, k)
  rw [hm, ho]

/-- The tested value of an attempt with offsets `o` and masks `m` leaves the interval. -/
def OutR (bl : BinLay) (s : St 4) (o : Fin 256 → Fin 128 → Fin 64) (m : Fin 8 → Fin 128 → ℤ) :
    Prop :=
  ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((o p k).val - 32))

theorem not_inRange {P d : ℕ} {lo hi : ℤ} {y : Fin P → Fin d → ℤ} (h : ¬ InRange lo hi y) :
    ∃ p k, ¬ (lo ≤ y p k ∧ y p k ≤ hi) := by
  by_contra hc
  exact h fun p k => by
    by_contra hpk
    exact hc ⟨p, k, hpk⟩

theorem count_le (bl : BinLay) (s : St 4) (I : Finset (Fin 128 → ℤ)) :
    ∑ o : Fin 256 → Fin 128 → Fin 64,
        #((Fintype.piFinset fun _ : Fin 8 => I).filter (OutR bl s o)) ≤
      #(badAll I (ycell bl s) (xcell bl s)) := by
  rw [← card_sigma]
  refine card_le_card_of_injOn splitAtt (fun x => ?_) (splitAtt_injective.injOn)
  rw [mem_coe, mem_sigma, mem_filter, Fintype.mem_piFinset]
  rintro ⟨-, hm, hr⟩
  obtain ⟨p, k, hpk⟩ := not_inRange hr
  exact mem_badAll_of (fun r => hm _) (hm _) (p, k) (z4_eq bl s x.2 p k) hpk

theorem card_offsets : (Fintype.card (Fin 256 → Fin 128 → Fin 64) : ℝ) =
    (64 : ℝ) ^ Fintype.card (Fin 256 × Fin 128) := by
  rw [← Fintype.card_congr (Equiv.curry (Fin 256) (Fin 128) (Fin 64)), Fintype.card_fun,
    Fintype.card_fin]
  push_cast
  rfl

theorem cancel_aux {u e N J : ℝ} (hN : 0 < N) (hJ : 0 < J) (h : u * N * J ≤ J * N * e) :
    u ≤ e := by
  have h5 : u * (N * J) ≤ e * (N * J) := by linarith
  exact le_of_mul_le_mul_right h5 (by positivity)

theorem charge_aux {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64))
        (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ OutR bl s a.2 m) ≤
      eps (E4 bl s) := by
  have hI0 : (0 : ℝ) < #I := by
    have hs0 : (0 : ℝ) < #(shell 128 31) := by
      rw [card_shell_128]
      unfold cardShell
      norm_num
    have h' : 12 * (#(shell 128 31) : ℝ) ≤ 25 * #I := by exact_mod_cast hI.mass
    linarith
  have hJ : (0 : ℝ) < (#I : ℝ) ^ 8 := pow_pos hI0 8
  have h1 := uPr_prod_avg
    (fun a : (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64) =>
      ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧ OutR bl s a.2 m)
    (fun o => (#((Fintype.piFinset fun _ : Fin 8 => I).filter (OutR bl s o)) : ℝ) /
      (#I : ℝ) ^ 8)
    (fun o => (le_div_iff₀ hJ).2 ((mul_comm _ _).trans_le (hP (OutR bl s o))))
  rw [← sum_div, le_div_iff₀ hJ] at h1
  have h2 := (Nat.cast_le (α := ℝ)).2 (count_le bl s I)
  rw [Nat.cast_sum] at h2
  have h3 := charge_total hI (ycell bl s) (xcell bl s) (fun c => ycell_dominated bl s hs c)
    (fun c => ycell_abs bl s hs c) (fun c => xcell_abs bl s c) (fun c => xcell_sq bl s c)
    (by simp) (ycell_energy bl s)
  have h4 := (h1.trans h2).trans h3
  rw [card_offsets] at h4
  exact cancel_aux (by positivity) hJ h4

/-- **Encoding charge** (`orbit.md`, "Encoding charge"; `completeness.md` Section 7.6). For a
legal `S_4`, every filter between the two level sets and every layout of the binary cells: in
one L4 attempt, the probability that the pool gives eight masks, all in the inner level set, and
the tested value `z_4 + o` leaves `[−2080, 2015]` in some coordinate is at most `ε(E(S_4))`. -/
theorem encoding_charge {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) :=
  charge_aux hI hP bl s hs

/-- The charge below an energy threshold `e4`, and the number of `budget.encoding_bound` at
`E*_4 = 24,558,997.5`. -/
theorem encoding_charge_le {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) {e4 : ℝ}
    (he : E4 bl s ≤ e4) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤ eps e4 :=
  (encoding_charge hI hP bl s hs).trans (eps_mono he)

theorem encoding_charge_star {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s)
    (he : E4 bl s ≤ 49117995 / 2) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      0.000157056 :=
  (encoding_charge_le hI hP bl s hs he).trans eps_star

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## Links to the other slices -/

/-- `Facts` from the form in which `Terminal.lean` and `Filter.lean` state isotropy: the cross
moments vanish and the diagonal second moment is `31/128`. -/
theorem facts_of_isotropic {I : Finset (Fin 128 → ℤ)} (hsub : I ⊆ shell 128 31)
    (hneg : ∀ c ∈ I, -c ∈ I) (hmass : 12 * #(shell 128 31) ≤ 25 * #I)
    (cross : ∀ i j, i ≠ j → ∑ c ∈ I, c i * c j = 0)
    (diag : ∀ i, 128 * ∑ c ∈ I, c i ^ 2 = #I * 31) : Facts I := by
  refine ⟨hsub, hneg, hmass, fun x => le_of_eq ?_⟩
  have hm : ∀ i j, ∑ c ∈ I, ((c i : ℤ) : ℝ) * (c j : ℝ) =
      if i = j then (#I : ℝ) * (31 / 128) else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      have h1 := congrArg (Int.cast : ℤ → ℝ) (diag i)
      push_cast at h1
      rw [itePos rfl]
      have e : ∑ c ∈ I, ((c i : ℤ) : ℝ) * (c i : ℝ) = ∑ c ∈ I, ((c i : ℤ) : ℝ) ^ 2 :=
        sum_congr rfl fun c _ => by ring
      rw [e]
      linarith
    · have h1 := congrArg (Int.cast : ℤ → ℝ) (cross i j h)
      push_cast at h1
      rw [iteNeg h]
      exact h1
  have e1 : ∀ c : Fin 128 → ℤ, (∑ i, x i * (c i : ℝ)) ^ 2 =
      ∑ i, ∑ j, x i * x j * ((c i : ℝ) * (c j : ℝ)) := fun c => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [e1]
  rw [sum_comm]
  have e2 : ∀ i, ∑ c ∈ I, ∑ j, x i * x j * ((c i : ℝ) * (c j : ℝ)) =
      x i ^ 2 * ((#I : ℝ) * (31 / 128)) := fun i => by
    rw [sum_comm]
    simp only [← mul_sum, hm, mul_ite, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  simp only [e2]
  rw [← sum_mul]
  ring

theorem uPr_le_add3 {α : Type} [Fintype α] {A B C D : α → Prop}
    (h : ∀ a, A a → B a ∨ C a ∨ D a) : uPr α A ≤ uPr α B + uPr α C + uPr α D := by
  simp only [uPr_card]
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hsub : univ.filter A ⊆ univ.filter B ∪ univ.filter C ∪ univ.filter D := fun a => by
    simp only [mem_filter, mem_univ, true_and, mem_union]
    intro ha
    rcases h a ha with hb | hc | hd
    · exact Or.inl (Or.inl hb)
    · exact Or.inl (Or.inr hc)
    · exact Or.inr hd
  have h1 := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  exact_mod_cast h1

/-- **One L4 attempt, split as `completeness.md` Section 7 splits it**: an attempt that is not
admitted has no eight inner masks, or has them and breaks the cap, or has them and leaves the
range; the last event is charged `ε(E(S_4))`. -/
theorem not_adm4_le {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpper F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ¬ adm4 F bl s a) ≤
      uPr (At 4) (fun a => ¬ ∃ m, poolMasks F 8 a.1 = some m ∧ ∀ r, Inner (m r)) +
        uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Inner (m r)) ∧
          ¬ normSq (z4 bl s m) ≤ 776026197) + eps (E4 bl s) := by
  refine (uPr_le_add3 fun a ha => ?_).trans (add_le_add (le_refl _) (encoding_charge hI hP bl s hs))
  by_cases hG : ∃ m, poolMasks F 8 a.1 = some m ∧ ∀ r, Inner (m r)
  · obtain ⟨m, hm, hin⟩ := hG
    by_cases hc : normSq (z4 bl s m) ≤ 776026197
    · exact Or.inr (Or.inr ⟨m, hm, hin, fun hr => ha ⟨m, hm, hc, hr⟩⟩)
    · exact Or.inr (Or.inl ⟨m, hm, hin, hc⟩)
  · exact Or.inl hG

end C1

end AkitaOffset

/-! # Restated: `FieldDigits.lean`, the digit law up to `fZ_le_64` -/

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

/-! ### The marginal digit laws (generated by `fielddigits/gen.py` from `budget.field_stats`) -/

/-- Row `i`, column `e`: the number of `v` in `Z_q` whose base-16 digit `i` is `e - 8`. -/
def law16 : List (List ℤ) :=
  [[268435449, 268435449, 268435449, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450, 268435450],
   [268435440, 268435440, 268435440, 268435440, 268435440, 268435440, 268435453, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456],
   [268435357, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456, 268435456]]

/-- Row `i`, column `e`: the number of `v` in `Z_q` whose base-32 digit `i` is `e - 16`. -/
def law32 : List (List ℤ) :=
  [[134217724, 134217724, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217725, 134217724],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217727, 134217696, 134217696, 134217696, 134217726, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217629, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728, 134217728],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 519552446, 1073741824, 1073741824, 1073741824, 554189279, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Row `i`, column `e`: the number of `v` in `Z_q` whose base-64 digit `i` is `e - 32`. -/
def law64 : List (List ℤ) :=
  [[67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108863, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862, 67108862],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108847, 67108800, 67108846, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108765, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108765, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108765, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864, 67108864],
   [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 528349102, 1073741824, 1073741824, 1073741824, 545392623, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-! ### The three layouts of C1 -/

theorem layout16 : Layout 16 8 2004318071 2290649224 99 4294967296 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

theorem layout32 : Layout 32 7 2147483598 17734058512 15586574914 19881542111 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

theorem layout64 : Layout 64 6 2147483598 34905131040 32757647442 37052614639 where
  hb := by norm_num
  hmin := by decide +kernel
  hs := by decide +kernel
  hT := by norm_num [q]
  hA := by norm_num [q]
  hE := by norm_num
  hlt := by norm_num

/-! ### Marginal laws and the two moments of the digit energy -/

/-- The weight that reads the square of digit `i`. -/
def U1 (i : ℕ) : ℕ → ℤ → ℤ := fun k x => if k = i then x ^ 2 else 1

/-- The weight that reads the product of the squares of digits `i` and `j`. -/
def U2 (i j : ℕ) : ℕ → ℤ → ℤ := fun k x => U1 i k x * U1 j k x

/-- The weight that reads the event "digit `i` is `d`". -/
def Um (i : ℕ) (d : ℤ) : ℕ → ℤ → ℤ := fun k x => if k = i then (if x = d then 1 else 0) else 1

/-- The sum over `Z_q` of the product of the digit functions `u`, as a closed recursion. -/
def dp (b δ A E : ℕ) (u : ℕ → ℤ → ℤ) : ℤ :=
  pre b (fun i e => u i ((e : ℤ) - half b)) δ E - pre b (fun i e => u i ((e : ℤ) - half b)) δ A

/-- The digit energy of one field element: the sum of its squared digits (`f_b` of
completeness-v2.md, the unit of `budget.digit_moments`). -/
def fZ (b δ : ℕ) (v : Zq) : ℤ := ∑ i ∈ range δ, digit b δ (fieldRep b δ v) i ^ 2

section Law

variable {b δ T s A E : ℕ} (g : Layout b δ T s A E)
include g

/-- The marginal law of digit `i`. -/
theorem Layout.card_digit {i : ℕ} (hi : i < δ) (d : ℤ) :
    (#(univ.filter fun v : Zq => digit b δ (fieldRep b δ v) i = d) : ℤ)
      = dp b δ A E (Um i d) := by
  rw [dp, ← g.sum_prod (Um i d), card_filter, Nat.cast_sum]
  refine sum_congr rfl fun v _ => ?_
  simp [Um, prod_ite_eq', hi]

theorem Layout.sum_f : ∑ v : Zq, fZ b δ v = psum (fun i => dp b δ A E (U1 i)) δ := by
  rw [psum_eq]
  unfold fZ
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [dp, ← g.sum_prod (U1 i)]
  refine sum_congr rfl fun v _ => ?_
  simp [U1, prod_ite_eq', mem_range.1 hi]

theorem Layout.sum_f_sq :
    ∑ v : Zq, fZ b δ v ^ 2 = psum (fun i => psum (fun j => dp b δ A E (U2 i j)) δ) δ := by
  simp only [psum_eq]
  unfold fZ
  rw [sum_congr rfl fun v _ => (pow_two _).trans (sum_mul_sum _ _ _ _), sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [dp, ← g.sum_prod (U2 i j)]
  refine sum_congr rfl fun v _ => ?_
  simp only [U2]
  rw [prod_mul_distrib]
  simp only [U1, prod_ite_eq', hi, hj, ↓reduceIte]

/-- The range of the digit energy: `k` balanced digits and a top digit in `[lo − h, hi − h]`. -/
theorem Layout.fZ_le (h lo hi k : ℕ) (c : ℤ) (hδ : δ = k + 1) (hh : half b = h) (hb2 : b = 2 * h)
    (hlo : lo * b ^ (δ - 1) ≤ A) (hhi : E ≤ (hi + 1) * b ^ (δ - 1)) (hhb : hi < b)
    (hc : ∀ x : ℤ, (lo : ℤ) - h ≤ x → x ≤ (hi : ℤ) - h → x ^ 2 ≤ c) (v : Zq) :
    fZ b δ v ≤ k * (h : ℤ) ^ 2 + c := by
  have htop := g.top_mem lo hi (by omega) hlo hhi hhb v
  have hlow : ∀ i ∈ range k, digit b δ (fieldRep b δ v) i ^ 2 ≤ (h : ℤ) ^ 2 := by
    intro i hi
    have hd := g.digit_mem v (i := i) (by have := mem_range.1 hi; omega)
    have hb2' : (b : ℤ) = 2 * (h : ℤ) := by exact_mod_cast hb2
    rw [hh, hb2'] at hd
    exact sq_le_sq' hd.1 (by linarith [hd.2])
  subst hδ
  unfold fZ
  rw [sum_range_succ]
  refine add_le_add ((sum_le_sum hlow).trans (by simp)) ?_
  rw [Nat.add_sub_cancel, hh] at htop
  exact hc _ htop.1 htop.2

end Law

theorem S1_16 : psum (fun i => dp 16 8 99 4294967296 (U1 i)) 8 = 738734331487 := by
  decide +kernel

theorem S2_16 :
    psum (fun i => psum (fun j => dp 16 8 99 4294967296 (U2 i j)) 8) 8 = 140058864403591 := by
  decide +kernel

theorem S1_32 : psum (fun i => dp 32 7 15586574914 19881542111 (U1 i)) 7 = 2209760664406 := by
  decide +kernel

theorem S2_32 :
    psum (fun i => psum (fun j => dp 32 7 15586574914 19881542111 (U2 i j)) 7) 7
      = 1288515957080302 := by
  decide +kernel

theorem S1_64 : psum (fun i => dp 64 6 32757647442 37052614639 (U1 i)) 6 = 7340099066751 := by
  decide +kernel

theorem S2_64 :
    psum (fun i => psum (fun j => dp 64 6 32757647442 37052614639 (U2 i j)) 6) 6
      = 14550724254099567 := by
  decide +kernel

/-- **Exact first and second integer moments** of the digit energy (`budget.digit_moments`). -/
theorem sum_fZ_16 : ∑ v : Zq, fZ 16 8 v = 738734331487 := layout16.sum_f.trans S1_16
theorem sum_fZ_sq_16 : ∑ v : Zq, fZ 16 8 v ^ 2 = 140058864403591 := layout16.sum_f_sq.trans S2_16
theorem sum_fZ_32 : ∑ v : Zq, fZ 32 7 v = 2209760664406 := layout32.sum_f.trans S1_32
theorem sum_fZ_sq_32 : ∑ v : Zq, fZ 32 7 v ^ 2 = 1288515957080302 :=
  layout32.sum_f_sq.trans S2_32
theorem sum_fZ_64 : ∑ v : Zq, fZ 64 6 v = 7340099066751 := layout64.sum_f.trans S1_64
theorem sum_fZ_sq_64 : ∑ v : Zq, fZ 64 6 v ^ 2 = 14550724254099567 :=
  layout64.sum_f_sq.trans S2_64

/-- **The marginal digit laws** (`budget.digit_marginals`): digit `i` equals `e − h` for exactly
`law[i][e]` elements of `Z_q`. -/
theorem marginal16 (i : Fin 8) (e : Fin 16) :
    (#(univ.filter fun v : Zq => digit 16 8 (fieldRep 16 8 v) i = ((e : ℕ) : ℤ) - 8) : ℤ)
      = (law16.getD i []).getD e 0 := by
  rw [layout16.card_digit i.2]
  revert i e
  decide +kernel

theorem marginal32 (i : Fin 7) (e : Fin 32) :
    (#(univ.filter fun v : Zq => digit 32 7 (fieldRep 32 7 v) i = ((e : ℕ) : ℤ) - 16) : ℤ)
      = (law32.getD i []).getD e 0 := by
  rw [layout32.card_digit i.2]
  revert i e
  decide +kernel

theorem marginal64 (i : Fin 6) (e : Fin 64) :
    (#(univ.filter fun v : Zq => digit 64 6 (fieldRep 64 6 v) i = ((e : ℕ) : ℤ) - 32) : ℤ)
      = (law64.getD i []).getD e 0 := by
  rw [layout64.card_digit i.2]
  revert i e
  decide +kernel

/-- **Ranges.** Every base-16 digit lies in `[−8, 7]`, the top digit included. -/
theorem digit16_mem (v : Zq) (i : Fin 8) :
    -8 ≤ digit 16 8 (fieldRep 16 8 v) i ∧ digit 16 8 (fieldRep 16 8 v) i ≤ 7 := by
  have h := layout16.digit_mem v i.2
  have e : half 16 = 8 := by norm_num [half]
  rw [e] at h
  exact ⟨h.1, by have := h.2; push_cast at this; linarith⟩

/-- The top base-32 digit lies in `[−2, 2]`. -/
theorem top32_mem (v : Zq) :
    -2 ≤ digit 32 7 (fieldRep 32 7 v) 6 ∧ digit 32 7 (fieldRep 32 7 v) 6 ≤ 2 := by
  have h := layout32.top_mem 14 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num) v
  norm_num [half] at h
  exact h

/-- The top base-64 digit lies in `[−2, 2]`. -/
theorem top64_mem (v : Zq) :
    -2 ≤ digit 64 6 (fieldRep 64 6 v) 5 ∧ digit 64 6 (fieldRep 64 6 v) 5 ≤ 2 := by
  have h := layout64.top_mem 30 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num) v
  norm_num [half] at h
  exact h

theorem fZ_le_32 (v : Zq) : fZ 32 7 v ≤ 1540 := by
  have h := layout32.fZ_le 16 14 18 6 4 rfl (by norm_num [half]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x h1 h2 => by norm_num at h1 h2; nlinarith) v
  norm_num at h
  exact h

theorem fZ_le_64 (v : Zq) : fZ 64 6 v ≤ 5124 := by
  have h := layout64.fZ_le 32 30 34 5 4 rfl (by norm_num [half]) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun x h1 h2 => by norm_num at h1 h2; nlinarith) v
  norm_num at h
  exact h

end FieldDigits

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## 1. The encoding charge for the exact filter -/

section OuterFacts

theorem enc_isShell_iff {d : ℕ} (w : ℕ) (c : Fin d → ℤ) :
    Enc.IsShell w c ↔ AkitaFilter.IsShell w c := by
  unfold Enc.IsShell AkitaFilter.IsShell
  refine and_congr_right fun _ => ?_
  constructor <;> intro h <;> convert h

theorem enc_shell_eq {d : ℕ} [NeZero d] (w : ℕ) : Enc.shell d w = AkitaFilter.shell d w := by
  ext c
  rw [Enc.mem_shell, AkitaFilter.mem_shell, enc_isShell_iff]

/-- The signed permutation `act 1 d` is negation: `X^d = −1`. -/
theorem act_one_self {d : ℕ} [NeZero d] (c : Fin d → ℤ) : AkitaFilter.act 1 d c = -c := by
  funext i
  unfold AkitaFilter.act
  have := AkitaFilter.nega_add_mul c i 1
  rw [AkitaFilter.nega_of_lt] at this
  simpa using this

/-- Every spectral level set of the shell is closed under negation
(`AkitaFilter.level_invariant` at `X^d`), with a strict or a weak threshold. -/
theorem shellSpectral_neg {d : ℕ} [NeZero d] (w : ℕ) (p : ℝ → Prop) (c : Fin d → ℤ)
    (h : AkitaFilter.IsShell w c ∧ AkitaFilter.Spectral p c) :
    AkitaFilter.IsShell w (-c) ∧ AkitaFilter.Spectral p (-c) := by
  have h1 := AkitaFilter.level_invariant (d := d) w p 1 d (Nat.coprime_one_left _) c
    (AkitaFilter.mem_level.2 h)
  rw [act_one_self] at h1
  exact AkitaFilter.mem_level.1 h1

/-- The outer level set of the shell is closed under negation. -/
theorem outer_neg (c : Fin 128 → ℤ) (h : Shell31 c ∧ Outer c) : Shell31 (-c) ∧ Outer (-c) := by
  rw [shell31_iff, outer_iff] at h ⊢
  exact shellSpectral_neg 31 _ c h

theorem enc_card_shell {d : ℕ} [NeZero d] (w : ℕ) : #(Enc.shell d w) = d.choose w * 2 ^ w := by
  rw [enc_shell_eq, AkitaFilter.card_shell]

theorem mass_arith {s i a x : ℕ} (h1 : 25 * a = 12 * x) (h2 : s = x) (h3 : a ≤ i) :
    12 * s ≤ 25 * i := by omega

/-- **`Enc.Facts` for the accepted set of the exact filter**, from its three properties: it is
the outer level set of the shell, it has at least `12/25` of the shell (`AkitaFilter.accFloor`)
and it is isotropic. It lies in the shell, is closed under negation and has second-moment matrix
`(31/128)·Id`. -/
theorem facts_of_outer {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c)
    (hfloor : AkitaFilter.accFloor ≤ #I) (hiso : Isotropic I) : Facts I :=
  facts_of_isotropic
    (fun c hc => Enc.mem_shell.2 ((enc_isShell_iff 31 c).2 ((shell31_iff c).1 ((hI c).1 hc).1)))
    (fun c hc => (hI _).2 (outer_neg c ((hI c).1 hc)))
    (mass_arith (a := AkitaFilter.accFloor) (x := Nat.choose 128 31 * 2 ^ 31)
      AkitaFilter.accFloor_eq (enc_card_shell (d := 128) 31) hfloor)
    hiso.cross hiso.diag

/-- `Enc.Facts` for `outerMasks`, the accepted set of `outerFilter`. No hypothesis. -/
theorem outerFacts : Facts outerMasks :=
  facts_of_outer mem_outerMasks accFloor_le_outerMasks outerMasks_isotropic

end OuterFacts

/-- `PoolUpper` of `Encoding.lean` with `Outer` for `Inner`: on the event that the pool gives
`W` masks, all in the outer level set, the masks are at most as likely as `W` independent
uniform draws from `I`. The text is `encoding/p42_charge.lean` lines 41 to 45 with the two
names replaced, copied by `l4attempt/build.sh`. -/
def PoolUpperOuter (F : Filter) (I : Finset (Fin 128 → ℤ)) (W n : ℕ) : Prop :=
  ∀ Q : (Fin W → Fin 128 → ℤ) → Prop,
    (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, Outer (m r)) ∧ Q m) ≤
      #((Fintype.piFinset fun _ : Fin W => I).filter Q)

/-- The upper form of the product law for a filter whose accepted masks are exactly `I`, with
any side condition `R` on the masks. From the exact identity `poolMasks_exact`. -/
theorem poolUpper_of {F : Filter} {I : Finset (Fin 128 → ℤ)}
    (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ F.acc c) (W n : ℕ) (R : (Fin 128 → ℤ) → Prop)
    (Q : (Fin W → Fin 128 → ℤ) → Prop) :
    (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, R (m r)) ∧ Q m) ≤
      #((Fintype.piFinset fun _ : Fin W => I).filter Q) := by
  have hne : Nonempty (Fin n → Fin (2 ^ 130)) := ⟨fun _ => ⟨0, by positivity⟩⟩
  have hex := poolMasks_exact hI n W Q
  have hmono : uPr (Fin n → Fin (2 ^ 130))
      (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, R (m r)) ∧ Q m)
      ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
        (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ Q m) :=
    uPr_mono fun a ⟨m, hm, _, hQ⟩ =>
      ⟨m, hm, Fintype.mem_piFinset.mpr fun r => poolMasks_mem hI hm r, hQ⟩
  have h1 := uPr_le_one (fun a : Fin n → Fin (2 ^ 130) => (poolMasks F W a).isSome)
  have hK : (0 : ℝ) ≤ #((Fintype.piFinset fun _ : Fin W => I).filter Q) := by positivity
  have hI0 : (0 : ℝ) ≤ (#I : ℝ) ^ W := by positivity
  calc (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130))
        (fun a => ∃ m, poolMasks F W a = some m ∧ (∀ r, R (m r)) ∧ Q m)
      ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
        (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ Q m) :=
        mul_le_mul_of_nonneg_left hmono hI0
    _ = uPr (Fin n → Fin (2 ^ 130)) (fun a => (poolMasks F W a).isSome)
        * #((Fintype.piFinset fun _ : Fin W => I).filter Q) := by rw [mul_comm, hex]
    _ ≤ 1 * #((Fintype.piFinset fun _ : Fin W => I).filter Q) :=
        mul_le_mul_of_nonneg_right h1 hK
    _ = #((Fintype.piFinset fun _ : Fin W => I).filter Q) := one_mul _

/-- **`PoolUpperOuter` for the exact filter**, for every pool size and mask count. No
hypothesis. -/
theorem poolUpperOuter (W n : ℕ) : PoolUpperOuter outerFilter outerMasks W n := fun Q =>
  poolUpper_of (F := outerFilter) mem_outerMasks W n Outer Q

/-- `charge_aux` of `Encoding.lean` with `Outer` for `Inner`. The statement and the proof are
`encoding/p42_charge.lean` lines 99 to 126 with the names replaced and no other change, copied
by `l4attempt/build.sh`: the proof reads `Facts I` and the pool law only. -/
theorem charge_aux_outer {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpperOuter F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr ((Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64))
        (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Outer (m r)) ∧ OutR bl s a.2 m) ≤
      eps (E4 bl s) := by
  have hI0 : (0 : ℝ) < #I := by
    have hs0 : (0 : ℝ) < #(shell 128 31) := by
      rw [card_shell_128]
      unfold cardShell
      norm_num
    have h' : 12 * (#(shell 128 31) : ℝ) ≤ 25 * #I := by exact_mod_cast hI.mass
    linarith
  have hJ : (0 : ℝ) < (#I : ℝ) ^ 8 := pow_pos hI0 8
  have h1 := uPr_prod_avg
    (fun a : (Fin 172 → Fin (2 ^ 130)) × (Fin 256 → Fin 128 → Fin 64) =>
      ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Outer (m r)) ∧ OutR bl s a.2 m)
    (fun o => (#((Fintype.piFinset fun _ : Fin 8 => I).filter (OutR bl s o)) : ℝ) /
      (#I : ℝ) ^ 8)
    (fun o => (le_div_iff₀ hJ).2 ((mul_comm _ _).trans_le (hP (OutR bl s o))))
  rw [← sum_div, le_div_iff₀ hJ] at h1
  have h2 := (Nat.cast_le (α := ℝ)).2 (count_le bl s I)
  rw [Nat.cast_sum] at h2
  have h3 := charge_total hI (ycell bl s) (xcell bl s) (fun c => ycell_dominated bl s hs c)
    (fun c => ycell_abs bl s hs c) (fun c => xcell_abs bl s c) (fun c => xcell_sq bl s c)
    (by simp) (ycell_energy bl s)
  have h4 := (h1.trans h2).trans h3
  rw [card_offsets] at h4
  exact cancel_aux (by positivity) hJ h4

/-- **Encoding charge, `Outer` form** (`Encoding.lean`'s `encoding_charge` with `Outer` for
`Inner`): for `Facts I` and `PoolUpperOuter F I 8 172`, a legal `S_4` and any layout, one L4
attempt has the pool give eight masks, all in the outer level set, and the tested value `z_4 + o`
outside `[−2080, 2015]` with probability at most `ε(E(S_4))`. -/
theorem encoding_charge_outer {I : Finset (Fin 128 → ℤ)} (hI : Facts I) {F : Filter}
    (hP : PoolUpperOuter F I 8 172) (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks F 8 a.1 = some m ∧ (∀ r, Outer (m r)) ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) :=
  charge_aux_outer hI hP bl s hs

/-- The encoding charge of the exact filter, for any finite set `I` that is its accepted set. -/
theorem encoding_charge_of {I : Finset (Fin 128 → ℤ)} (hI : ∀ c, c ∈ I ↔ Shell31 c ∧ Outer c)
    (hfloor : AkitaFilter.accFloor ≤ #I) (hiso : Isotropic I) (bl : BinLay) (s : St 4)
    (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) := by
  have hP : PoolUpperOuter outerFilter I 8 172 := fun Q =>
    poolUpper_of (F := outerFilter) hI 8 172 Outer Q
  refine le_trans (uPr_mono fun a h => ?_)
    (encoding_charge_outer (facts_of_outer hI hfloor hiso) hP bl s hs)
  obtain ⟨m, hm, hr⟩ := h
  exact ⟨m, hm, fun r => ((hI _).mp (poolMasks_mem (F := outerFilter) hI hm r)).2, hr⟩

/-- **Encoding charge of the exact filter** (`orbit.md`, "Encoding charge"; completeness.md
Section 7.6). For a legal `S_4` and every layout of the binary cells: in one L4 attempt of the
edited protocol, the probability that the pool gives eight masks and the tested value `z_4 + o`
leaves `[−2080, 2015]` in some coordinate is at most `ε(E(S_4))`. No hypothesis. -/
theorem encoding_charge_exact (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      eps (E4 bl s) :=
  encoding_charge_of mem_outerMasks accFloor_le_outerMasks outerMasks_isotropic bl s hs

/-- The charge at the threshold `E*_4 = 24,558,997.5`: at most `0.000157056`. -/
theorem encoding_charge_exact_star (bl : BinLay) (s : St 4) (hs : Legal4 s)
    (he : E4 bl s ≤ 49117995 / 2) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))) ≤
      0.000157056 :=
  (encoding_charge_exact bl s hs).trans ((eps_mono he).trans eps_star)

end C1

end AkitaOffset

namespace AkitaOffset

namespace C1

open OffsetDigit Enc

/-! ## 2. One L4 attempt: the cap by Markov, and the admission probability -/

/-- **Pool and cap by Markov** (completeness.md Section 2.3; the proof of `admT_prob` of
`Terminal.lean` for any level). For a filter with the sampling law `PoolLaw F I W n g` on a
nonempty isotropic set `I`, cells `c` of physical energy at most `x` and a cap `cap > 0`: the
pool gives `W` masks of `I` whose fold `z` has `‖z‖² ≤ cap` with probability at least
`g (1 − 31 x / cap)`. -/
theorem pool_cap_prob {g : ℝ} {F : Filter} {I : Finset (Fin 128 → ℤ)} (hne : I.Nonempty)
    (hI : Isotropic I) {W n : ℕ} (hlaw : PoolLaw F I W n g) (hg : 0 ≤ g) (P : ℕ)
    (c : ℕ → Fin 128 → ℤ) {cap : ℤ} (hcap : 0 < cap) {x : ℝ} (hE : energy (W * P) c ≤ x) :
    g * (1 - 31 * x / cap) ≤ uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin W => I) ∧ normSq (foldZ (P := P) m c) ≤ cap) := by
  have hlaw' := hlaw (fun m => normSq (foldZ (P := P) m c) ≤ cap)
  have hcapR : (0 : ℝ) < cap := by exact_mod_cast hcap
  have hI0 : (0 : ℝ) < (#I : ℝ) ^ W := by
    have : (0 : ℝ) < #I := by exact_mod_cast card_pos.2 hne
    positivity
  have hsum := iso_normSq hI hne W P c
  have hEn : energy (W * P) c = ((∑ p : Fin P, ∑ r : Fin W, ∑ j,
      pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j : ℤ) : ℝ) :=
    energy_rows W P c
  set En : ℤ := ∑ p : Fin P, ∑ r : Fin W, ∑ j,
      pack (c (r.val * P + p.val)) j * pack (c (r.val * P + p.val)) j with hEnd
  set Pi := Fintype.piFinset fun _ : Fin W => I with hPi
  have hcardPi : (#Pi : ℝ) = (#I : ℝ) ^ W := by
    rw [hPi, Fintype.card_piFinset]
    simp
  have hbad : cap * (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℤ)
      ≤ (#I : ℤ) ^ W * (31 * En) := by
    rw [← hsum]
    calc cap * (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℤ)
        = ∑ m ∈ Pi.filter (fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap), cap := by
          rw [sum_const, nsmul_eq_mul]
          ring
      _ ≤ ∑ m ∈ Pi.filter (fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap),
            normSq (foldZ (P := P) m c) :=
          sum_le_sum fun m hm => (not_le.1 (mem_filter.1 hm).2).le
      _ ≤ ∑ m ∈ Pi, normSq (foldZ (P := P) m c) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => by
            unfold normSq
            exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hsplit : (#(Pi.filter fun m => normSq (foldZ (P := P) m c) ≤ cap) : ℝ)
      + #(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) = (#I : ℝ) ^ W := by
    rw [← hcardPi]
    exact_mod_cast Finset.card_filter_add_card_filter_not _
  have hbad' : (cap : ℝ) * #(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap)
      ≤ (#I : ℝ) ^ W * (31 * x) := by
    have h1 : ((cap * (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℤ) : ℤ) : ℝ)
        ≤ (((#I : ℤ) ^ W * (31 * En) : ℤ) : ℝ) := by exact_mod_cast hbad
    push_cast at h1
    have h2 : (#I : ℝ) ^ W * (31 * (En : ℝ)) ≤ (#I : ℝ) ^ W * (31 * x) :=
      mul_le_mul_of_nonneg_left (by rw [← hEn]; linarith) hI0.le
    linarith
  have hgood : (#I : ℝ) ^ W * (1 - 31 * x / cap)
      ≤ #(Pi.filter fun m => normSq (foldZ (P := P) m c) ≤ cap) := by
    have e : (#I : ℝ) ^ W * (1 - 31 * x / cap)
        = (#I : ℝ) ^ W - (#I : ℝ) ^ W * (31 * x) / cap := by ring
    rw [e]
    have h3 : (#(Pi.filter fun m => ¬ normSq (foldZ (P := P) m c) ≤ cap) : ℝ)
        ≤ (#I : ℝ) ^ W * (31 * x) / cap := by
      rw [le_div_iff₀ hcapR]
      linarith
    linarith
  have h4 : (#I : ℝ) ^ W * (g * (1 - 31 * x / cap))
      ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
        m ∈ Pi ∧ normSq (foldZ (P := P) m c) ≤ cap) := by
    calc (#I : ℝ) ^ W * (g * (1 - 31 * x / cap))
        = g * ((#I : ℝ) ^ W * (1 - 31 * x / cap)) := by ring
      _ ≤ g * #(Pi.filter fun m => normSq (foldZ (P := P) m c) ≤ cap) :=
          mul_le_mul_of_nonneg_left hgood hg
      _ ≤ (#I : ℝ) ^ W * uPr (Fin n → Fin (2 ^ 130)) (fun a => ∃ m, poolMasks F W a = some m ∧
            m ∈ Pi ∧ normSq (foldZ (P := P) m c) ≤ cap) := by
          convert hlaw'
  exact le_of_mul_le_mul_left h4 hI0

/-- An event on the first component has the same probability on the product. -/
theorem uPr_fst {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (A : α → Prop) :
    uPr (α × β) (fun a => A a.1) = uPr α A :=
  (bal_fst (α := α) (β := β)).uPr A

/-- **Pool and cap at L4** (completeness-v2.md Section 7.2, first term): for the exact filter and
every `S_4` with `E(S_4) ≤ x`, one attempt has the pool give eight masks with
`‖z_4‖² ≤ cap_L4 = 776,026,197` with probability at least `(1 − 2^-79)(1 − 31 x / cap_L4)`. -/
theorem cap4_prob (bl : BinLay) (s : St 4) {x : ℝ} (hE : E4 bl s ≤ x) :
    (1 - 1 / 2 ^ 79) * (1 - 31 * x / 776026197) ≤
      uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
        normSq (z4 bl s m) ≤ 776026197) := by
  obtain ⟨I, -, hne, hI, hlaw⟩ := maskLawExact_L4
  have h := pool_cap_prob hne hI hlaw (by norm_num) 256 (cells lay4 bl s) (cap := 776026197)
    (by norm_num) (x := x) hE
  have hc : ((776026197 : ℤ) : ℝ) = 776026197 := by norm_num
  rw [hc] at h
  refine h.trans ?_
  have h2 := uPr_fst (β := Fin 256 → Fin 128 → Fin 64)
    (fun a : Fin 172 → Fin (2 ^ 130) => ∃ m, poolMasks outerFilter 8 a = some m ∧
      (m ∈ Fintype.piFinset fun _ : Fin 8 => I) ∧
      normSq (foldZ (P := 256) m (cells lay4 bl s)) ≤ 776026197)
  rw [← h2]
  exact uPr_mono fun a ⟨m, hm, _, hcap⟩ => ⟨m, hm, hcap⟩

/-- An attempt that passes the pool and the cap is admitted or leaves the range; the second
event is charged `ε(E(S_4))`. -/
theorem adm4_ge (bl : BinLay) (s : St 4) (hs : Legal4 s) :
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
        normSq (z4 bl s m) ≤ 776026197) - eps (E4 bl s)
      ≤ uPr (At 4) (adm4 outerFilter bl s) := by
  have h := uPr_le_add_of_imp (α := At 4)
    (A := fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (B := adm4 outerFilter bl s)
    (C := fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      ¬ InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32)))
    (fun a ⟨m, hm, hcap⟩ => by
      by_cases hr : InRange (-2080) 2015 (fun p k => z4 bl s m p k + ((a.2 p k).val - 32))
      · exact Or.inl ⟨m, hm, hcap, hr⟩
      · exact Or.inr ⟨m, hm, hr⟩)
  have h2 := encoding_charge_exact bl s hs
  linarith

/-- **The admission probability of one L4 attempt** (completeness-v2.md Section 7.2): for the
exact filter and a legal `S_4` with `E(S_4) ≤ e4`, one attempt is admitted with probability at
least `a_4 − ε(e4)`, with `a_4 = g_8 (1 − 31 e4 / cap_L4)` and `g_8 = 1 − 2^-79`. -/
theorem adm4_prob (bl : BinLay) (s : St 4) (hs : Legal4 s) {e4 : ℝ} (hE : E4 bl s ≤ e4) :
    (1 - 1 / 2 ^ 79) * (1 - 31 * e4 / 776026197) - eps e4
      ≤ uPr (At 4) (adm4 outerFilter bl s) := by
  have h1 := cap4_prob bl s hE
  have h2 := adm4_ge bl s hs
  have h3 := eps_mono hE
  linarith

/-- The constant `a_4` at `E*_4 = 24,558,997.5` with `g_8 = 1 − 2^-79`: at least `0.01893914`. -/
theorem a4_star :
    (0.01893914 : ℝ) ≤ (1 - 1 / 2 ^ 79) * (1 - 31 * (49117995 / 2) / 776026197) := by
  norm_num

/-- At `E*_4 = 24,558,997.5` one L4 attempt is admitted with probability at least
`0.018782 ≤ a_4 − ε(E*_4)`. -/
theorem adm4_prob_star (bl : BinLay) (s : St 4) (hs : Legal4 s)
    (hE : E4 bl s ≤ 49117995 / 2) : 0.018782 ≤ uPr (At 4) (adm4 outerFilter bl s) := by
  have h1 := adm4_prob bl s hs hE
  have h2 := eps_star
  have h3 := a4_star
  linarith

/-! ## 3. The L4 exhaustion row -/

/-- Row `T_4ex` of `Model.lean` for the one filter of the edited protocol: `Row4ex` with
`F = outerFilter` in place of "every `F : Filter`". -/
def Row4exExact (e4 τ : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Fin 4096 → At 4) (fun a => ∀ k, ¬ adm4 outerFilter bl s (a k)) ≤ τ

/-- **Row `T_4ex` for the exact filter** (completeness-v2.md Section 7.2): for every legal `S_4`
with `E(S_4) ≤ e4 ≤ 24,558,997.5`, all 4,096 attempts are rejected with probability at most
`(1 − 0.018782)^4096 ≤ 2·10⁻³⁴`. No hypothesis. -/
theorem row4exExact {e4 : ℝ} (he : e4 ≤ 49117995 / 2) : Row4exExact e4 (2 / 10 ^ 34) := by
  intro bl s hs hE
  have hlow := adm4_prob_star bl s hs (hE.trans he)
  have hp1 := uPr_le_one (adm4 outerFilter bl s)
  rw [uPr_exhaust]
  refine (pow_le_pow_left₀ (by linarith)
    (by linarith : 1 - uPr (At 4) (adm4 outerFilter bl s) ≤ 1 - 0.018782) 4096).trans ?_
  have h1 : ((1 : ℝ) - 0.018782) ^ 16 ≤ 0.73836 := by norm_num
  have h2 : (0.73836 : ℝ) ^ 16 ≤ 0.00781 := by norm_num
  have h3 : (0.00781 : ℝ) ^ 16 ≤ 2 / 10 ^ 34 := by norm_num
  have h0 : (0 : ℝ) ≤ (1 - 0.018782) ^ 16 := pow_nonneg (by norm_num) 16
  calc ((1 : ℝ) - 0.018782) ^ 4096 = ((((1 : ℝ) - 0.018782) ^ 16) ^ 16) ^ 16 := by
        rw [← pow_mul, ← pow_mul]
    _ ≤ ((0.73836 : ℝ) ^ 16) ^ 16 :=
        pow_le_pow_left₀ (pow_nonneg h0 16) (pow_le_pow_left₀ h0 h1 16) 16
    _ ≤ (0.00781 : ℝ) ^ 16 := pow_le_pow_left₀ (pow_nonneg (by norm_num) 16) h2 16
    _ ≤ 2 / 10 ^ 34 := h3

/-- Row `T_4ex` for the exact filter at the table value `10⁻¹²` and the threshold
`E*_4 = 24,558,997.5`. -/
theorem row4exExact_table : Row4exExact (49117995 / 2) 0.000000000001 := fun bl s h1 h2 =>
  (row4exExact le_rfl bl s h1 h2).trans (by norm_num)

/-! ## 4. The selection ratio at L4 and the L5 entry energy row -/

/-- `L4Ratio` of `Terminal.lean` for the one filter of the edited protocol (completeness-v2.md
Section 7.3): for every legal `S_4` with `E(S_4) ≤ e4`, one attempt passes the pool and the cap
with probability at most `r4` times the probability that it is admitted. -/
def L4RatioExact (e4 r4 : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (At 4) (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧
      normSq (z4 bl s m) ≤ 776026197) ≤ r4 * uPr (At 4) (adm4 outerFilter bl s)

/-- **The selection ratio at L4 for the exact filter** (completeness-v2.md Section 7.3). With
`x = Pr_1[pool and cap] ≥ a_4` and `p = Pr_1[admitted] ≥ x − ε(E*_4)`: `x ≤ r̄_4 p` with
`r̄_4 = 1.0083621 ≥ a_4 / (a_4 − ε(E*_4))`. Under the exact filter the pool event is the event
`G_4`, so the term `1 − g_8` of the paper's `r̄_4` does not appear. No hypothesis. -/
theorem l4RatioExact {e4 : ℝ} (he : e4 ≤ 49117995 / 2) : L4RatioExact e4 1.0083621 := by
  intro bl s hs hE
  have h1 := cap4_prob bl s (hE.trans he)
  have h2 := adm4_ge bl s hs
  have h3 := (eps_mono (hE.trans he)).trans eps_star
  have h4 := a4_star
  linarith

/-- Row `T_5in`, energy, of `Model.lean` for the one filter of the edited protocol: `Row5inE`
with `F = outerFilter` in place of "every `F : Filter`". -/
def Row5inEExact (e4 e5 τ : ℝ) : Prop :=
  ∀ (bl : BinLay) (s : St 4), Legal4 s → E4 bl s ≤ e4 →
    uPr (Ph 4 × (Fin 4096 → At 4))
      (fun w => ∃ s5, firstSome 4096 (fun k => try4 outerFilter bl s w.1 (w.2 k)) = some s5 ∧
        e5 < E5 s5) ≤ τ

/-- **The field digit law** `FieldLaw64` that `Terminal.lean` takes as a hypothesis, from
`FieldDigits.lean`: `f64` is `FieldDigits.fZ 64 6`. -/
theorem fieldLaw64 : FieldLaw64 :=
  ⟨FieldDigits.sum_fZ_64, FieldDigits.sum_fZ_sq_64, FieldDigits.fZ_le_64⟩

/-- `row5inE` of `Terminal.lean` for the exact filter: the proof of
`terminal/part6_row5.lean` with `outerFilter` for `F`. -/
theorem row5inEExact_of (hF : FieldLaw64) {e4 r4 : ℝ} (hR : L4RatioExact e4 r4) (hr0 : 0 ≤ r4)
    {e5 : ℝ} (he5 : mu5 + 572607 ≤ e5) :
    Row5inEExact e4 e5
      (r4 * Real.exp (-((572607 : ℝ) ^ 2) / (2 * (22595696813 + 6830 * 572607 / 3)))) := by
  intro bl s hs hE
  refine uPr_firstSome_ratio (adm4 outerFilter bl s)
    (fun a => ∃ m, poolMasks outerFilter 8 a.1 = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun φ a => try4 outerFilter bl s φ a) (fun s5 => e5 < E5 s5)
    (fun φ a s5 => try4_some_adm outerFilter bl s φ a s5)
    (fun φ a => try4_none_adm outerFilter bl s φ a)
    (fun a ⟨m, hm, hC, _⟩ => ⟨m, hm, hC⟩) 4096 hr0 (Real.exp_pos _).le ?_ (hR bl s hs hE)
  refine uPr_cond_le (P := Fin 172 → Fin (2 ^ 130)) (O := Fin 256 → Fin 128 → Fin 64)
    (Φ := Ph 4)
    (fun pool => ∃ m, poolMasks outerFilter 8 pool = some m ∧ normSq (z4 bl s m) ≤ 776026197)
    (fun pool u => ∃ s5, try4 outerFilter bl s u.2 (pool, u.1) = some s5 ∧ e5 < E5 s5) ?_
  rintro pool ⟨m, hm, hC⟩
  refine uPr_comp_le (bal_equiv (Equiv.prodComm (Fin 256 → Fin 128 → Fin 64) (Ph 4)))
    (A := fun u : Ph 4 × (Fin 256 → Fin 128 → Fin 64) =>
      e5 < E5 (mkWit (fun p k => z4 bl s m p k + (((u.2 p k).val : ℤ) - 32)) u.1))
    ?_ (entry5 hF (z4 bl s m) hC he5)
  rintro p ⟨s5, h, hE5⟩
  obtain ⟨m', hm', -, rfl⟩ := bind_ite_some h
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  exact hE5

theorem mu5_star : mu5 + 572607 ≤ 45049062.5 := by
  unfold mu5
  norm_num

/-- **Row `T_5in`, energy, for the exact filter** (completeness-v2.md Section 7.4 with
Lemma 5.3′, ratio form): for `e4 ≤ E*_4 = 24,558,997.5` and `e5 ≥ E*_5 = 45,049,062.5`, the row
holds with `r̄_4 · tail_5 ≤ 1.0083621 · 0.001049355 ≤ 0.0010581299`. No hypothesis. -/
theorem row5inEExact {e4 : ℝ} (he4 : e4 ≤ 49117995 / 2) {e5 : ℝ} (he5 : 45049062.5 ≤ e5) :
    Row5inEExact e4 e5 0.0010581299 := fun bl s h1 h2 =>
  (row5inEExact_of fieldLaw64 (l4RatioExact he4) (by norm_num) (mu5_star.trans he5)
    bl s h1 h2).trans
    ((mul_le_mul_of_nonneg_left Bernstein.tail_5_le (by norm_num)).trans (by norm_num))

/-- Row `T_5in`, energy, for the exact filter at the old table value `0.001466622266` and the
thresholds `E*_4 = 24,558,997.5`, `E*_5 = 45,049,062.5`. -/
theorem row5inEExact_table : Row5inEExact (49117995 / 2) 45049062.5 0.001466622266 :=
  fun bl s h1 h2 => (row5inEExact le_rfl le_rfl bl s h1 h2).trans (by norm_num)

end C1

end AkitaOffset

end

#print axioms AkitaOffset.C1.outerFacts
#print axioms AkitaOffset.C1.poolUpperOuter
#print axioms AkitaOffset.C1.encoding_charge_outer
#print axioms AkitaOffset.C1.encoding_charge_exact
#print axioms AkitaOffset.C1.encoding_charge_exact_star
#print axioms AkitaOffset.C1.pool_cap_prob
#print axioms AkitaOffset.C1.cap4_prob
#print axioms AkitaOffset.C1.adm4_prob
#print axioms AkitaOffset.C1.adm4_prob_star
#print axioms AkitaOffset.C1.row4exExact
#print axioms AkitaOffset.C1.row4exExact_table
#print axioms AkitaOffset.C1.l4RatioExact
#print axioms AkitaOffset.C1.fieldLaw64
#print axioms AkitaOffset.C1.row5inEExact_of
#print axioms AkitaOffset.C1.row5inEExact
#print axioms AkitaOffset.C1.row5inEExact_table
